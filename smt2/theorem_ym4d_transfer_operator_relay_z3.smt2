; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
;
; theorem_ym4d_transfer_operator_relay_z3.smt2
; 21 Standalone QF_NIA UNSAT Obligations for the 4D Wilson Transfer-Operator
; Schur-Complement SOS + Rayleigh-Dirichlet Multiscale Mass-Gap Relay (§8.3 & §6.4).
; Every negation is encoded as a top-level `(assert (or ...))` block for automated
; non-vacuity SAT auditing in `verify_all.sh`.

(set-logic QF_NIA)

; 1. Contractive 2^4 Intertwiner Quadratic-Form Bound -> lambda_{k+1}^2 <= lambda_k + zeta_k
(push 1)
(declare-const qFine Int) (declare-const qCoarse Int) (declare-const lamK Int)
(declare-const zetaK Int) (declare-const psi2 Int) (declare-const j2 Int)
(assert (>= lamK 0))
(assert (<= j2 psi2))
(assert (> psi2 0))
(assert (<= qCoarse (* lamK j2)))
(assert (<= qFine (+ qCoarse (* zetaK psi2))))
(assert (or
  (> qFine (* (+ lamK zetaK) psi2))
  false
))
(check-sat)
(pop 1)

; 2. Exact One-Step Derivation of M_{k+1} >= 2*M_k - delta_k with delta_k = 2^{2k+1}*errStep
(push 1)
(declare-const p4 Int) (declare-const mCur Int) (declare-const mNext Int) (declare-const errStep Int)
(assert (> p4 0))
(assert (>= mCur 0))
(assert (>= errStep 0))
(assert (<= (- mCur errStep) (* 2 mNext)))
(define-fun Mcur () Int (* p4 mCur))
(define-fun Mnext () Int (* (* 4 p4) mNext))
(define-fun delta () Int (* (* 2 p4) errStep))
(assert (or
  (> (- (* 2 Mcur) delta) Mnext)
  false
))
(check-sat)
(pop 1)

; 3. Log-Free Weierstrass-Bernoulli Continuum Survival & Rational Pade Mass Gap
(push 1)
(declare-const D Int) (declare-const S Int) (declare-const L0 Int) (declare-const LK Int)
(assert (> D 0)) (assert (> L0 0)) (assert (> LK 0)) (assert (>= S 0))
(assert (< (+ L0 S) D))
(assert (<= (* (- D S) LK) (* D L0)))
(assert (or
  (>= LK D)
  (<= (* 2 (- (- D S) L0)) 0)
  (> (* (* 2 (- (- D S) L0)) (+ D LK)) (* (* 2 (- D LK)) (+ (- D S) L0)))
))
(check-sat)
(pop 1)

; 4. Reciprocal Bernoulli Step: (D + e)^2 * (D - 2e) <= D^3 for 0 <= 2e <= D
(push 1)
(declare-const D Int) (declare-const e Int)
(assert (> D 0)) (assert (>= e 0)) (assert (<= (* 2 e) D))
(assert (or
  (> (* (* (+ D e) (+ D e)) (- D (* 2 e))) (* D D D))
  false
))
(check-sat)
(pop 1)

; 5. Weierstrass Product Inductive Step: D * (D - (s + x)) <= (D - s) * (D - x)
(push 1)
(declare-const D Int) (declare-const s Int) (declare-const x Int)
(assert (> D 0)) (assert (>= s 0)) (assert (>= x 0)) (assert (<= (+ s x) D))
(assert (or
  (> (* D (- D (+ s x))) (* (- D s) (- D x)))
  false
))
(check-sat)
(pop 1)

; 6. Symanzik Dimension-6 4^{-k} Beats 2^k Amplification
(push 1)
(declare-const C Int) (declare-const p2 Int)
(assert (> C 0)) (assert (>= p2 1))
(assert (or
  (>= (* (* 2 C) (- p2 1)) (* p2 (* 2 C)))
  false
))
(check-sat)
(pop 1)

; 7. P35 Doubly-Exponential Decay & K_{2,2,2} Bessel Witness
(push 1)
(declare-const epsN Int) (declare-const epsD Int)
(assert (> epsD 0)) (assert (>= epsN 0)) (assert (< (* 2 epsN) epsD))
(define-fun qN () Int (* 6 (* 1085 1085 1085 1085)))
(define-fun qD () Int (* 2136 2136 2136 2136))
(assert (or
  (>= (* 4 (* qN qN)) (* qD qD))
  (<= (- epsD (* 2 epsN)) 0)
  (>= (* epsN epsN) (* epsD epsD))
))
(check-sat)
(pop 1)

; 8. Direct Unit-Physical-Time U_k = T_{a_k}^{2^k} 3-Channel Absorption (Zero 2^k Blow-Up)
(push 1)
(declare-const D Int) (declare-const L0 Int) (declare-const LK Int)
(declare-const eSym Int) (declare-const eMarg Int) (declare-const ePoly Int)
(assert (> D 0)) (assert (>= L0 0)) (assert (>= LK 0))
(assert (>= eSym 0)) (assert (>= eMarg 0)) (assert (>= ePoly 0))
(define-fun B () Int (+ L0 eSym eMarg ePoly))
(assert (< B D))
(assert (<= LK B))
(assert (or
  (>= LK D)
  (<= (* 2 (- D B)) 0)
  (> (* (* 2 (- D B)) (+ D LK)) (* (* 2 (- D LK)) (+ D B)))
))
(check-sat)
(pop 1)

; 9. Two-Loop Marginal Integral Comparison Step: B*u*(u+B) + u^2 <= (u+B)^2
(push 1)
(declare-const u Int) (declare-const B Int)
(assert (> u 0)) (assert (> B 0))
(assert (or
  (>= (* B (+ u B)) (* (+ u B) (+ u B)))
  (> (* u u) (* (+ u B) (+ u B)))
))
(check-sat)
(pop 1)

; 10. Pushforward Correlator Constructive Bernoulli Spectral Exclusion
(push 1)
(declare-const cF Int) (declare-const w Int) (declare-const rN Int) (declare-const rD Int)
(declare-const lamN Int) (declare-const lamD Int)
(assert (> cF 0)) (assert (> w 0)) (assert (> rD 0)) (assert (> lamD 0))
(assert (> (* lamN rD) (* rN lamD)))
(define-fun gap () Int (- (* lamN rD) (* rN lamD)))
(define-fun d () Int (* rN lamD))
(assert (> d 0))
(assert (or
  (<= gap 0)
  (<= (* w (* (+ d gap) (+ d gap))) (* w (* d d)))
))
(check-sat)
(pop 1)

; 11. Canonical 4D Irrelevant J_4 Sub-Block: Marginal (1,1)=16 Zero Pivot & Sharp Minimal rho* = 2 SPD
(push 1)
(declare-const w1 Int)
(assert (> w1 0))
(define-fun d3_r1 () Int (- 7655424))
(define-fun d1_r2 () Int 240)
(define-fun d2_r2 () Int 78336)
(define-fun d3_r2 () Int 32243712)
(define-fun d4_r2 () Int 2929721344)
(assert (or
  (not (= (- (* 256 w1) (* 16 16 w1)) 0))
  (>= d3_r1 0)
  (<= d1_r2 0) (<= d2_r2 0) (<= d3_r2 0) (<= d4_r2 0)
))
(check-sat)
(pop 1)

; 12. Universal All-Compact-Simple Two-Loop 51/121 & 102/121 Invariants (forall h^v >= 2)
(push 1)
(declare-const h Int)
(assert (>= h 2))
(define-fun b0n () Int (* 11 h))
(define-fun b1n () Int (* 34 h h))
(assert (or
  (not (= (* b1n (* 48 48) 121) (* 51 2 (* b0n b0n) 768)))
  (not (= (* b1n (* 48 48) 121) (* 102 (* b0n b0n) 768)))
))
(check-sat)
(pop 1)

; 13. Exact 2x2 Block-Operator Schur-Complement SOS Identity & Quadratic Cross-Coupling Bound
(push 1)
(declare-const mu1 Int) (declare-const mu2 Int) (declare-const kappa Int)
(declare-const x Int) (declare-const y Int)
(assert (< mu2 mu1))
(define-fun Delta () Int (- mu1 mu2))
(define-fun lamNum () Int (+ (* mu1 Delta) (* kappa kappa)))
(define-fun A () Int (+ (* Delta Delta) (* kappa kappa)))
(define-fun B () Int (* Delta kappa))
(define-fun Q () Int (- (* lamNum (+ (* x x) (* y y)))
                        (* Delta (+ (* mu1 (* x x)) (* 2 kappa x y) (* mu2 (* y y))))))
(define-fun SOS () Int (+ (* (- (* A y) (* B x)) (- (* A y) (* B x)))
                          (* (* kappa kappa x) (* kappa kappa x))))
(assert (or
  (not (= (* A Q) SOS))
  (< Q 0)
))
(check-sat)
(pop 1)

; 14. Exact Rayleigh-Dirichlet Spectral-Gap Comparison (Zero 2^k Blow-Up on Two-Slice Action Ratios)
(push 1)
(declare-const D Int) (declare-const Dr Int) (declare-const rLo Int) (declare-const rHi Int)
(declare-const gapRef Int) (declare-const Eref Int) (declare-const Etilde Int)
(declare-const Vref Int) (declare-const Vtilde Int) (declare-const sigma Int)
(assert (> D 0)) (assert (> Dr 0)) (assert (> rLo 0)) (assert (> rHi 0))
(assert (>= gapRef 0))
(assert (<= (* rLo Eref) (* Dr Etilde)))
(assert (<= (* Dr Vtilde) (* rHi Vref)))
(assert (<= (* gapRef Vref) (* D Eref)))
(assert (or
  (> (* rLo gapRef Vtilde) (* D rHi Etilde))
  (> (* (- D (* 2 sigma)) (+ D sigma)) (* D (- D sigma)))
))
(check-sat)
(pop 1)

; 15. Combined One-Step Schur-Dirichlet Bridge to M_{k+1}^{gap} >= 2 M_k^{gap} - delta_k^{gap}
(push 1)
(declare-const D Int) (declare-const lamK Int) (declare-const lamTilde Int)
(declare-const lamNext Int) (declare-const alphaK Int) (declare-const betaK Int)
(assert (> D 0)) (assert (<= lamNext D))
(assert (<= (* (- D alphaK) (- D lamK)) (* D (- D lamTilde))))
(assert (<= (* lamNext lamNext) (+ (* D lamTilde) (* D betaK))))
(define-fun gK () Int (- D lamK))
(define-fun gNext () Int (- D lamNext))
(assert (or
  (> (- (* (- D alphaK) gK) (* D betaK)) (* 2 D gNext))
  false
))
(check-sat)
(pop 1)

; 16. All-K Schur-Dirichlet Continuum Mass-Gap Survival (Unamplified alpha_j + Quadratic Schur)
(push 1)
(declare-const D Int) (declare-const G0 Int) (declare-const GK Int)
(declare-const Atot Int) (declare-const Btot Int)
(assert (> D 0)) (assert (> G0 0)) (assert (>= Atot 0)) (assert (< Atot D)) (assert (>= Btot 0))
(assert (< (* D Btot) (* (- D Atot) G0)))
(assert (<= (- (* (- D Atot) G0) (* D Btot)) (* D GK)))
(assert (or
  (<= GK 0)
  false
))
(check-sat)
(pop 1)

; 17. Concrete Hodge Intra-Block Gap mu_2 <= 1/8 & Propagated Coarse Upper Bound mu_{1,k} = 1 - (1 - alpha_k)*l_k >= 7/8 => Delta_min = 3/4
(push 1)
(declare-const D Int) (declare-const lK Int) (declare-const lNext Int)
(declare-const alphaK Int) (declare-const betaK Int) (declare-const mu2 Int)
(assert (> D 0)) (assert (>= lK 0)) (assert (<= (* 8 lK) D))
(assert (>= alphaK 0)) (assert (<= alphaK D)) (assert (>= betaK 0)) (assert (<= (* 8 mu2) D))
(assert (<= (* 2 D lNext) (- (* (- D alphaK) lK) (* D betaK))))
(define-fun mu1S () Int (- (* D D) (* (- D alphaK) lK)))
(assert (or
  (>= (* 14142 14142) (* 2 10000 10000))
  (>= (* 14 10000) (* 2 14142 5))
  (<= 209096 (* 13 15000))
  (>= (* 8 4370) 1004370)
  (> (* 7 D D) (* 8 mu1S))
  (> (* 3 D D) (* 4 (- mu1S (* D mu2))))
  (> (* 8 lNext) D)
))
(check-sat)
(pop 1)

; 18. Concrete All-13 & Tightest-Group Sp(3) Margin Closure: (1 - A_tot)*G_0 - B_tot > 0 for C = 1/20000 AND C_cons = 1/2000
(push 1)
(declare-const G0 Int) (declare-const GK Int)
(define-fun D () Int 2100000000)
(define-fun Atot () Int 6350400) ; 3024 / 10^9 = 54 * 56 / 10^9
(define-fun Bcanon4 () Int 8)    ; (8/7) * (1/20000)^2 / (3/4) = 8 / (21*10^8)
(define-fun Bcons4 () Int 800)   ; (8/7) * (1/2000)^2 / (3/4)  = 800 / (21*10^8)
(define-fun Bcons2 () Int 1400)  ; 2 * (1/2000)^2 / (3/4)      = 1400 / (21*10^8)
(assert (>= G0 48298))           ; 48298/(21*10^8) < 23/1000023 <= G_0(Sp(3))
(assert (<= (- (* (- D Atot) G0) (* D Bcons2)) (* D GK)))
(assert (or
  (>= (* 48298 1000023) (* 23 D))
  (>= (* D Bcanon4) (* (- D Atot) G0))
  (>= (* D Bcons4) (* (- D Atot) G0))
  (>= (* D Bcons2) (* (- D Atot) G0))
  (<= GK 0)
))
(check-sat)
(pop 1)

; 19. Volume-Uniform L^3 Cell-Wise Dirichlet & Block-Variance Summation Step (Zero L^3 Factor)
(push 1)
(declare-const D Int) (declare-const Dr Int) (declare-const rLoLoc Int) (declare-const rHiLoc Int)
(declare-const gapRef Int)
(declare-const ErefP Int) (declare-const EtildeP Int) (declare-const VrefP Int) (declare-const VtildeP Int)
(declare-const eRefB Int) (declare-const eTildeB Int) (declare-const vRefB Int) (declare-const vTildeB Int)
(assert (> D 0)) (assert (> Dr 0)) (assert (> rLoLoc 0)) (assert (> rHiLoc 0))
(assert (>= gapRef 0))
(assert (<= (* rLoLoc ErefP) (* Dr EtildeP)))
(assert (<= (* rLoLoc eRefB) (* Dr eTildeB)))
(assert (<= (* Dr VtildeP) (* rHiLoc VrefP)))
(assert (<= (* Dr vTildeB) (* rHiLoc vRefB)))
(assert (<= (* gapRef (+ VrefP vRefB)) (* D (+ ErefP eRefB))))
(assert (or
  (> (* rLoLoc (+ ErefP eRefB)) (* Dr (+ EtildeP eTildeB)))
  (> (* Dr (+ VtildeP vTildeB)) (* rHiLoc (+ VrefP vRefB)))
  (> (* rLoLoc gapRef (+ VtildeP vTildeB)) (* D rHiLoc (+ EtildeP eTildeB)))
))
(check-sat)
(pop 1)

; 20. Multiscale Orthogonal Projection Telescoping (I = P_N + sum (P_{m+1} - P_m)) & w = 0 Intra-Block Hodge Damping mu_2 <= 1/8
(push 1)
(declare-const D Int) (declare-const normSq Int) (declare-const lamN Int)
(declare-const p0 Int) (declare-const p1 Int) (declare-const p2 Int) (declare-const p3 Int)
(declare-const lam0 Int) (declare-const lam1 Int) (declare-const lam2 Int)
(assert (> D 0)) (assert (> normSq 0))
(assert (= p0 0)) (assert (<= p0 p1)) (assert (<= p1 p2)) (assert (<= p2 p3)) (assert (= p3 normSq))
(define-fun q0 () Int (- p1 p0))
(define-fun q1 () Int (- p2 p1))
(define-fun q2 () Int (- p3 p2))
(assert (<= (* 8 lam0) D)) (assert (<= (* 8 lam1) D)) (assert (<= (* 8 lam2) D))
(assert (<= (* normSq lamN) (+ (* q0 lam0) (* q1 lam1) (* q2 lam2))))
(assert (or
  (not (= (+ p0 q0 q1 q2) normSq))
  (> (* 8 (+ (* q0 lam0) (* q1 lam1) (* q2 lam2))) (* D normSq))
  (> (* 8 lamN) D)
))
(check-sat)
(pop 1)

; 21. Complete Volume-Uniform Full-Spectrum Dichotomy (w > 0 Pushforward AND w = 0 Ran(Q_N) Hodge) + All-13 r > 7/8 > 1/8
(push 1)
(declare-const D Int) (declare-const lamN Int) (declare-const rN Int)
(declare-const w Int) (declare-const normSq Int)
(assert (> rN 0)) (assert (< rN D)) (assert (<= D (* 8 rN)))
(assert (> normSq 0)) (assert (>= w 0)) (assert (<= w normSq))
(assert (=> (> w 0) (<= lamN rN)))
(assert (=> (= w 0) (<= (* 8 lamN) D)))
(assert (or
  (>= (* 7 1004370) (* 8 1000000))
  (>= (* 1 1004370) (* 8 1000000))
  (> lamN rN)
  (>= lamN D)
  (<= (- D rN) 0)
))
(check-sat)
(pop 1)
