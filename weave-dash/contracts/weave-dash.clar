;; WeaveDash - Zero-Knowledge Identity Verification Protocol

;; ============================================================
;; CONSTANTS
;; ============================================================

(define-constant CONTRACT-OWNER tx-sender)

(define-constant ERR-NOT-OWNER          (err u100))
(define-constant ERR-ALREADY-REGISTERED (err u101))
(define-constant ERR-NOT-REGISTERED     (err u102))
(define-constant ERR-NOT-VALIDATOR      (err u103))
(define-constant ERR-INSUFFICIENT-STAKE (err u104))
(define-constant ERR-INVALID-SCORE      (err u105))
(define-constant ERR-ALREADY-ATTESTED   (err u106))
(define-constant ERR-SELF-ATTEST        (err u107))
(define-constant ERR-INVALID-PARAMS     (err u108))
(define-constant ERR-ALREADY-VALIDATOR  (err u109))
(define-constant ERR-CLAIM-NOT-FOUND    (err u110))
(define-constant ERR-RECOVERY-EXISTS    (err u111))
(define-constant ERR-THRESHOLD-NOT-MET  (err u112))
(define-constant ERR-SHARE-ALREADY-SUBMITTED (err u113))

;; Minimum STX stake required to become a validator (in micro-STX)
(define-constant MIN-VALIDATOR-STAKE u1000000)

;; Maximum reputation score
(define-constant MAX-REPUTATION-SCORE u1000)

;; Number of attestations required to unlock full reputation
(define-constant FULL-ATTESTATION-THRESHOLD u5)

;; Slash amount for bad-actor validators (in micro-STX)
(define-constant SLASH-AMOUNT u100000)

;; Reward per valid attestation (in micro-STX)
(define-constant ATTESTATION-REWARD u10000)

;; Default recovery threshold (of N shares, need this many to recover)
(define-constant DEFAULT-RECOVERY-THRESHOLD u3)

;; ============================================================
;; DATA MAPS AND VARS
;; ============================================================

;; Global identity counter
(define-data-var identity-nonce uint u0)

;; Global validator count
(define-data-var validator-count uint u0)

;; Total attestations ever submitted
(define-data-var total-attestations uint u0)

;; Identity Thread: core identity record keyed by principal
(define-map identity-threads
    principal
    {
        identity-id:       uint,
        biometric-hash:    (buff 32),  ;; hash of biometric anchor
        created-at:        uint,       ;; block height
        reputation-score:  uint,
        attestation-count: uint,
        active:            bool,
        recovery-enabled:  bool
    }
)

;; Validator registry
(define-map validators
    principal
    {
        validator-id:        uint,
        staked-amount:       uint,
        attestations-issued: uint,
        slashes:             uint,
        active:              bool,
        registered-at:       uint
    }
)

;; Attestations: keyed by (subject, validator)
(define-map attestations
    { subject: principal, validator: principal }
    {
        attestation-id:  uint,
        score:           uint,   ;; 0-100 per attestation
        zk-proof-hash:   (buff 32),
        attested-at:     uint,
        revoked:         bool
    }
)

;; Selective disclosure claims
;; A claim proves an attribute (e.g., "age >= 18") without revealing raw data
(define-map disclosure-claims
    { owner: principal, claim-type: (string-ascii 64) }
    {
        claim-hash:     (buff 32),  ;; zk proof hash
        issued-at:      uint,
        expires-at:     uint,       ;; 0 = no expiry
        verified:       bool
    }
)

;; Identity recovery: distributed secret shares
(define-map recovery-configs
    principal   ;; identity owner
    {
        total-shares:  uint,
        threshold:     uint,
        shares-count:  uint,    ;; shares submitted so far
        completed:     bool
    }
)

;; Individual recovery share submissions
(define-map recovery-shares
    { owner: principal, guardian: principal }
    {
        share-hash: (buff 32),
        submitted-at: uint
    }
)

;; Multi-sig identity controls for organizations
(define-map multisig-identities
    principal   ;; org principal
    {
        required-signers: uint,
        signer-count:     uint,
        active:           bool
    }
)

(define-map multisig-signers
    { org: principal, signer: principal }
    bool
)

;; ============================================================
;; PRIVATE HELPERS
;; ============================================================

;; Compute a weighted reputation score from attestation count and average score
;; Uses a simple linear ramp capped at MAX-REPUTATION-SCORE
(define-private (compute-reputation (attest-count uint) (avg-score uint))
    (let (
        (raw (* attest-count avg-score))
        ;; Scale: each attestation contributes avg-score / FULL-ATTESTATION-THRESHOLD points
        (scaled (/ raw FULL-ATTESTATION-THRESHOLD))
    )
        (if (> scaled MAX-REPUTATION-SCORE)
            MAX-REPUTATION-SCORE
            scaled
        )
    )
)

;; Check that a principal has an active identity thread
(define-private (has-active-identity (who principal))
    (match (map-get? identity-threads who)
        thread (get active thread)
        false
    )
)

;; Check that a principal is an active validator
(define-private (is-active-validator (who principal))
    (match (map-get? validators who)
        v (get active v)
        false
    )
)

;; ============================================================
;; IDENTITY THREAD MANAGEMENT
;; ============================================================

;; Register a new identity thread
;; biometric-hash: sha256 of the biometric anchor (computed off-chain)
(define-public (register-identity (biometric-hash (buff 32)))
    (begin
        (asserts! (is-none (map-get? identity-threads tx-sender)) ERR-ALREADY-REGISTERED)
        (asserts! (> (len biometric-hash) u0) ERR-INVALID-PARAMS)
        (let ((new-id (+ (var-get identity-nonce) u1)))
            (var-set identity-nonce new-id)
            (map-set identity-threads tx-sender {
                identity-id:       new-id,
                biometric-hash:    biometric-hash,
                created-at:        block-height,
                reputation-score:  u0,
                attestation-count: u0,
                active:            true,
                recovery-enabled:  false
            })
            (ok new-id)
        )
    )
)

;; Deactivate own identity thread
(define-public (deactivate-identity)
    (let ((thread (unwrap! (map-get? identity-threads tx-sender) ERR-NOT-REGISTERED)))
        (map-set identity-threads tx-sender
            (merge thread { active: false })
        )
        (ok true)
    )
)

;; Read-only: get identity thread info
(define-read-only (get-identity (who principal))
    (map-get? identity-threads who)
)

;; Read-only: get reputation score for an identity
(define-read-only (get-reputation-score (who principal))
    (match (map-get? identity-threads who)
        thread (ok (get reputation-score thread))
        ERR-NOT-REGISTERED
    )
)

;; ============================================================
;; VALIDATOR REGISTRY
;; ============================================================

;; Register as a validator by staking STX
(define-public (register-validator)
    (begin
        (asserts! (is-none (map-get? validators tx-sender)) ERR-ALREADY-VALIDATOR)
        (asserts! (>= (stx-get-balance tx-sender) MIN-VALIDATOR-STAKE) ERR-INSUFFICIENT-STAKE)
        (try! (stx-transfer? MIN-VALIDATOR-STAKE tx-sender (as-contract tx-sender)))
        (let ((vid (+ (var-get validator-count) u1)))
            (var-set validator-count vid)
            (map-set validators tx-sender {
                validator-id:        vid,
                staked-amount:       MIN-VALIDATOR-STAKE,
                attestations-issued: u0,
                slashes:             u0,
                active:              true,
                registered-at:       block-height
            })
            (ok vid)
        )
    )
)

;; Validator withdraws stake and deactivates
(define-public (withdraw-validator-stake)
    (let ((v (unwrap! (map-get? validators tx-sender) ERR-NOT-VALIDATOR)))
        (asserts! (get active v) ERR-NOT-VALIDATOR)
        (let ((stake (get staked-amount v)))
            (try! (as-contract (stx-transfer? stake tx-sender tx-sender)))
            (map-set validators tx-sender
                (merge v { active: false, staked-amount: u0 })
            )
            (ok stake)
        )
    )
)

;; Owner can slash a misbehaving validator
(define-public (slash-validator (bad-actor principal))
    (begin
        (asserts! (is-eq tx-sender CONTRACT-OWNER) ERR-NOT-OWNER)
        (let ((v (unwrap! (map-get? validators bad-actor) ERR-NOT-VALIDATOR)))
            (asserts! (get active v) ERR-NOT-VALIDATOR)
            (let (
                (current-stake (get staked-amount v))
                (new-stake     (if (> current-stake SLASH-AMOUNT)
                                    (- current-stake SLASH-AMOUNT)
                                    u0))
            )
                (map-set validators bad-actor
                    (merge v {
                        staked-amount: new-stake,
                        slashes: (+ (get slashes v) u1),
                        active: (> new-stake u0)
                    })
                )
                (ok new-stake)
            )
        )
    )
)

;; Read-only: get validator info
(define-read-only (get-validator (who principal))
    (map-get? validators who)
)

;; ============================================================
;; ATTESTATION (REPUTATION WEAVING)
;; ============================================================

;; Submit an attestation for a subject identity
;; score: 0-100 quality score for this attestation
;; zk-proof-hash: hash of the zk-SNARK proof (verified off-chain / L2)
(define-public (submit-attestation
    (subject     principal)
    (score       uint)
    (zk-proof-hash (buff 32))
)
    (begin
        ;; Validator guard
        (asserts! (is-active-validator tx-sender) ERR-NOT-VALIDATOR)
        ;; Subject must have an active identity
        (asserts! (has-active-identity subject) ERR-NOT-REGISTERED)
        ;; No self-attestation
        (asserts! (not (is-eq tx-sender subject)) ERR-SELF-ATTEST)
        ;; No duplicate attestation from same validator
        (asserts! (is-none (map-get? attestations { subject: subject, validator: tx-sender }))
                  ERR-ALREADY-ATTESTED)
        ;; Score bounds
        (asserts! (<= score u100) ERR-INVALID-SCORE)

        (let (
            (attest-id (+ (var-get total-attestations) u1))
            (thread    (unwrap! (map-get? identity-threads subject) ERR-NOT-REGISTERED))
            (validator (unwrap! (map-get? validators tx-sender) ERR-NOT-VALIDATOR))
            (new-count (+ (get attestation-count thread) u1))
            ;; Simple running average for new reputation
            (old-rep   (get reputation-score thread))
            (new-rep   (compute-reputation new-count
                            (/ (+ (* old-rep (get attestation-count thread)) score)
                               new-count)))
        )
            (var-set total-attestations attest-id)

            ;; Store attestation record
            (map-set attestations
                { subject: subject, validator: tx-sender }
                {
                    attestation-id:  attest-id,
                    score:           score,
                    zk-proof-hash:   zk-proof-hash,
                    attested-at:     block-height,
                    revoked:         false
                }
            )

            ;; Update subject reputation
            (map-set identity-threads subject
                (merge thread {
                    attestation-count: new-count,
                    reputation-score:  new-rep
                })
            )

            ;; Update validator stats and reward
            (map-set validators tx-sender
                (merge validator {
                    attestations-issued: (+ (get attestations-issued validator) u1)
                })
            )
            (try! (as-contract (stx-transfer? ATTESTATION-REWARD tx-sender tx-sender)))

            (ok attest-id)
        )
    )
)

;; Validator revokes a previously issued attestation
(define-public (revoke-attestation (subject principal))
    (let (
        (key      { subject: subject, validator: tx-sender })
        (attest   (unwrap! (map-get? attestations key) ERR-CLAIM-NOT-FOUND))
        (thread   (unwrap! (map-get? identity-threads subject) ERR-NOT-REGISTERED))
    )
        (asserts! (is-active-validator tx-sender) ERR-NOT-VALIDATOR)
        (asserts! (not (get revoked attest)) ERR-INVALID-PARAMS)

        (map-set attestations key (merge attest { revoked: true }))

        ;; Reduce attestation count and recalculate reputation
        (let (
            (new-count (if (> (get attestation-count thread) u0)
                            (- (get attestation-count thread) u1)
                            u0))
        )
            (map-set identity-threads subject
                (merge thread {
                    attestation-count: new-count,
                    reputation-score:  (if (> new-count u0)
                                            (/ (* (get reputation-score thread) new-count)
                                               (get attestation-count thread))
                                            u0)
                })
            )
        )
        (ok true)
    )
)

;; Read-only: get attestation between subject and validator
(define-read-only (get-attestation (subject principal) (validator principal))
    (map-get? attestations { subject: subject, validator: validator })
)

;; ============================================================
;; SELECTIVE DISCLOSURE ENGINE
;; ============================================================

;; Register a selective disclosure claim
;; claim-type: human-readable attribute type e.g. "age-over-18", "kyc-tier-2"
;; claim-hash: zk proof hash computed off-chain
;; expires-at: block height at which claim expires; 0 = never
(define-public (register-claim
    (claim-type (string-ascii 64))
    (claim-hash (buff 32))
    (expires-at uint)
)
    (begin
        (asserts! (has-active-identity tx-sender) ERR-NOT-REGISTERED)
        (asserts! (> (len claim-hash) u0) ERR-INVALID-PARAMS)
        (map-set disclosure-claims
            { owner: tx-sender, claim-type: claim-type }
            {
                claim-hash:  claim-hash,
                issued-at:   block-height,
                expires-at:  expires-at,
                verified:    false
            }
        )
        (ok true)
    )
)

;; Validator verifies a claim (marks it verified after checking the zk proof off-chain)
(define-public (verify-claim (owner principal) (claim-type (string-ascii 64)))
    (begin
        (asserts! (is-active-validator tx-sender) ERR-NOT-VALIDATOR)
        (let ((claim (unwrap! (map-get? disclosure-claims { owner: owner, claim-type: claim-type })
                              ERR-CLAIM-NOT-FOUND)))
            (map-set disclosure-claims
                { owner: owner, claim-type: claim-type }
                (merge claim { verified: true })
            )
            (ok true)
        )
    )
)

;; Read-only: check if a claim is valid (exists, verified, and not expired)
(define-read-only (is-claim-valid (owner principal) (claim-type (string-ascii 64)))
    (match (map-get? disclosure-claims { owner: owner, claim-type: claim-type })
        claim
            (and
                (get verified claim)
                (or
                    (is-eq (get expires-at claim) u0)
                    (< block-height (get expires-at claim))
                )
            )
        false
    )
)

;; Read-only: get full claim details
(define-read-only (get-claim (owner principal) (claim-type (string-ascii 64)))
    (map-get? disclosure-claims { owner: owner, claim-type: claim-type })
)

;; ============================================================
;; IDENTITY RECOVERY - DISTRIBUTED SECRET SHARING
;; ============================================================

;; Enable recovery for own identity
;; total-shares: N total guardian shares
;; threshold: K shares needed to recover (K-of-N)
(define-public (enable-recovery (total-shares uint) (threshold uint))
    (begin
        (asserts! (has-active-identity tx-sender) ERR-NOT-REGISTERED)
        (asserts! (is-none (map-get? recovery-configs tx-sender)) ERR-RECOVERY-EXISTS)
        (asserts! (and (>= total-shares threshold) (> threshold u0)) ERR-INVALID-PARAMS)
        (let ((thread (unwrap! (map-get? identity-threads tx-sender) ERR-NOT-REGISTERED)))
            (map-set recovery-configs tx-sender {
                total-shares:  total-shares,
                threshold:     threshold,
                shares-count:  u0,
                completed:     false
            })
            (map-set identity-threads tx-sender
                (merge thread { recovery-enabled: true })
            )
            (ok true)
        )
    )
)

;; Guardian submits their recovery share for an identity owner
;; share-hash: hash of the secret share (actual share is held off-chain / encrypted)
(define-public (submit-recovery-share (owner principal) (share-hash (buff 32)))
    (begin
        (asserts! (has-active-identity owner) ERR-NOT-REGISTERED)
        (let ((config (unwrap! (map-get? recovery-configs owner) ERR-INVALID-PARAMS)))
            (asserts! (not (get completed config)) ERR-RECOVERY-EXISTS)
            (asserts! (is-none (map-get? recovery-shares { owner: owner, guardian: tx-sender }))
                      ERR-SHARE-ALREADY-SUBMITTED)
            (map-set recovery-shares
                { owner: owner, guardian: tx-sender }
                { share-hash: share-hash, submitted-at: block-height }
            )
            (let ((new-count (+ (get shares-count config) u1)))
                (map-set recovery-configs owner
                    (merge config {
                        shares-count: new-count,
                        completed:    (>= new-count (get threshold config))
                    })
                )
                (ok new-count)
            )
        )
    )
)

;; Read-only: check if recovery threshold has been met for an identity
(define-read-only (is-recovery-complete (owner principal))
    (match (map-get? recovery-configs owner)
        config (get completed config)
        false
    )
)

;; Read-only: get recovery config
(define-read-only (get-recovery-config (owner principal))
    (map-get? recovery-configs owner)
)

;; ============================================================
;; MULTI-SIGNATURE IDENTITY CONTROLS (Organizations)
;; ============================================================

;; Register an organization multi-sig identity
(define-public (register-multisig-identity (required-signers uint))
    (begin
        (asserts! (is-none (map-get? multisig-identities tx-sender)) ERR-ALREADY-REGISTERED)
        (asserts! (> required-signers u0) ERR-INVALID-PARAMS)
        (map-set multisig-identities tx-sender {
            required-signers: required-signers,
            signer-count:     u0,
            active:           true
        })
        (ok true)
    )
)

;; Add a signer to an org multi-sig identity
(define-public (add-multisig-signer (signer principal))
    (let ((org (unwrap! (map-get? multisig-identities tx-sender) ERR-NOT-REGISTERED)))
        (asserts! (get active org) ERR-NOT-REGISTERED)
        (asserts! (not (default-to false (map-get? multisig-signers { org: tx-sender, signer: signer })))
                  ERR-ALREADY-REGISTERED)
        (map-set multisig-signers { org: tx-sender, signer: signer } true)
        (map-set multisig-identities tx-sender
            (merge org { signer-count: (+ (get signer-count org) u1) })
        )
        (ok (+ (get signer-count org) u1))
    )
)

;; Remove a signer from an org multi-sig identity
(define-public (remove-multisig-signer (signer principal))
    (let ((org (unwrap! (map-get? multisig-identities tx-sender) ERR-NOT-REGISTERED)))
        (asserts! (get active org) ERR-NOT-REGISTERED)
        (asserts! (default-to false (map-get? multisig-signers { org: tx-sender, signer: signer }))
                  ERR-NOT-REGISTERED)
        (map-delete multisig-signers { org: tx-sender, signer: signer })
        (map-set multisig-identities tx-sender
            (merge org {
                signer-count: (if (> (get signer-count org) u0)
                                    (- (get signer-count org) u1)
                                    u0)
            })
        )
        (ok true)
    )
)

;; Read-only: check if an address is an authorized signer for an org
(define-read-only (is-org-signer (org principal) (signer principal))
    (default-to false (map-get? multisig-signers { org: org, signer: signer }))
)

;; Read-only: get multisig org info
(define-read-only (get-multisig-identity (org principal))
    (map-get? multisig-identities org)
)

;; ============================================================
;; PROTOCOL STATS (read-only)
;; ============================================================

(define-read-only (get-total-identities)
    (var-get identity-nonce)
)

(define-read-only (get-total-validators)
    (var-get validator-count)
)

(define-read-only (get-total-attestations)
    (var-get total-attestations)
)
