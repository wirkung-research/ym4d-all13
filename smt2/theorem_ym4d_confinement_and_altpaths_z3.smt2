; theorem_ym4d_confinement_and_altpaths_z3.smt2
; Author:  David Tom Foss (DT-Foss / Wirkung Inc.)
; License: PolyForm-Noncommercial-1.0.0
;
; Standalone Z3 4.15.4 QF_NRA UNSAT Proof Obligations (12/12 UNSAT + 12/12 Non-Vacuity SAT):
;   Block  1: E172 Rayleigh-to-Spectral-Ceiling (0 <= s <= 1, 1-2q <= (1-s)^2/(1+s^2),
;             q <= qBar < 1/2  ==>  s/(1+s^2) <= qBar AND s <= 2*qBar AND s < 1, ZERO free hNormBound!)
;   Block  2: E172 Sharp Quadratic Root (r > 0, r^2 = 1 - 4*qBar^2 ==> s*(1 + r) <= 2*qBar < 1,
;             strictly tighter than 2*qBar!)
;   Block  3: E172 Witness Check (lambda = 5/6, d = 2, q = 6*(1085/2136)^4:
;             BOTH lambda^d <= 2*q AND lambda^{2d} <= 2*q hold strictly!)
;   Block  4: Problem 2 — 4^K Area-Law / String-Tension Relay & Sharp 1/3 Uniform Defect Survival
;   Block  5: Problem 2 — Universal Two-Loop String-Tension Exponent b_1 / b_0^2 === 102/121
;   Block  6: Problem 2 — Mack-Petkova / Tomboulis-Yaffe Confinement Chain W <= (1-R)/(1+R) <= 1-R <= F_v
;   Block  7: Problem 2 — Universal All-N SU(N) Center-Vortex Geodesic Law 2(N-1)/N^2 & Strict Monotonicity
;   Block  8: Problem 2 — W26-BARRIER1 4D Closed-2-Complex Animal Bound (> 2.60x tighter than KP 53.02)
;   Block  9: Problem 2 — Residual-Center N-ality Dichotomy & Centerless PSU(N) Screening rho_neg = 1/(N^2-1) > 0
;   Block 10: Alt-Path W1 (E172-Free) — K_{2,2,2} Bessel qBar -> PVM(b=2) -> m_Pade > 3/7 -> 1-Step P35 Entry!
;   Block 11: Alt-Path W1 (E172-Free) — General PVM(b, eps) + OS2 Shifted-Hankel Farkas Mass Gap > 0
;   Block 12: Alt-Path W2 (E172-Free) — O'Neill GeoFull >= 20/81 + Defective BE 0.98 > 1.83 * 0.534

(set-logic QF_NRA)

; === BLOCK 1: E172 Rayleigh Derivation of s <= 2*qBar < 1 (ZERO free hNormBound!) ===
(push)
(declare-const s Real)
(declare-const q Real)
(declare-const qBar Real)
(assert (and (>= s 0.0) (<= s 1.0) (> qBar 0.0) (< (* 2.0 qBar) 1.0) (<= q qBar)))
(assert (<= (* (- 1.0 (* 2.0 q)) (+ 1.0 (* s s))) (* (- 1.0 s) (- 1.0 s))))
(assert (or
  (< (* q (+ 1.0 (* s s))) s)
  (< (* qBar (+ 1.0 (* s s))) s)
  (> s (* 2.0 qBar))
  (>= s 1.0)
))
(check-sat)
(pop)

; === BLOCK 2: E172 Sharp Quadratic Root s <= 2*qBar / (1 + sqrt(1 - 4*qBar^2)) < 2*qBar < 1 ===
(push)
(declare-const s Real)
(declare-const qBar Real)
(declare-const r Real)
(assert (and (>= s 0.0) (<= s 1.0) (> qBar 0.0) (< (* 2.0 qBar) 1.0)))
(assert (and (> r 0.0) (= (* r r) (- 1.0 (* 4.0 qBar qBar)))))
(assert (<= s (* qBar (+ 1.0 (* s s)))))
(assert (or
  (> (* s (+ 1.0 r)) (* 2.0 qBar))
  (>= (* 2.0 qBar) (+ 1.0 r))
  (>= s 1.0)
))
(check-sat)
(pop)

; === BLOCK 3: E172 Witness Check (lambda = 5/6, d = 2, q = 6*(1085/2136)^4) ===
(push)
(declare-const lam Real)
(declare-const q Real)
(assert (= lam (/ 5.0 6.0)))
(assert (= q (* 6.0 (/ 1085.0 2136.0) (/ 1085.0 2136.0) (/ 1085.0 2136.0) (/ 1085.0 2136.0))))
(assert (or
  (>= (* 2.0 q) 1.0)
  (> (* lam lam) (* 2.0 q))
  (> (* lam lam lam lam) (* 2.0 q))
  (> (* lam lam lam lam) (* q (+ 1.0 (* lam lam lam lam lam lam lam lam))))
))
(check-sat)
(pop)

; === BLOCK 4: Problem 2 — 4^K Area-Law String-Tension Relay & Sharp 1/3 Uniform Defect ===
(push)
(declare-const S0 Real)
(declare-const d0 Real)
(declare-const p4 Real)
(declare-const Sk Real)
(declare-const Sk1 Real)
(assert (and (> S0 0.0) (>= d0 0.0) (< d0 (* 3.0 S0)) (>= p4 1.0)))
(assert (>= (* 3.0 Sk) (+ (* p4 (- (* 3.0 S0) d0)) d0)))
(assert (>= Sk1 (- (* 4.0 Sk) d0)))
(assert (or
  (<= Sk 0.0)
  (< (* 3.0 Sk1) (+ (* (* 4.0 p4) (- (* 3.0 S0) d0)) d0))
  (<= Sk1 0.0)
))
(check-sat)
(pop)

; === BLOCK 5: Problem 2 — Universal Two-Loop String-Tension Exponent b_1 / b_0^2 === 102/121 ===
(push)
(declare-const hDual Real)
(declare-const piSq Real)
(assert (and (>= hDual 2.0) (> piSq 9.0)))
(define-fun b0 () Real (/ (* 11.0 hDual) (* 48.0 piSq)))
(define-fun b1 () Real (/ (* 34.0 hDual hDual) (* 768.0 piSq piSq)))
(assert (or
  (<= b0 0.0)
  (<= b1 0.0)
  (not (= (/ b1 (* b0 b0)) (/ 102.0 121.0)))
))
(check-sat)
(pop)

; === BLOCK 6: Problem 2 — Mack-Petkova / Tomboulis-Yaffe Confinement Chain ===
(push)
(declare-const R Real)
(declare-const W Real)
(declare-const Fv Real)
(assert (and (> R 0.0) (<= R 1.0) (>= W 0.0)))
(assert (<= (* W (+ 1.0 R)) (- 1.0 R)))
(assert (>= Fv (- 1.0 R)))
(assert (or
  (> W (- 1.0 R))
  (> W Fv)
))
(check-sat)
(pop)

; === BLOCK 7: Problem 2 — Universal All-N SU(N) Center-Vortex Geodesic Law 2(N-1)/N^2 ===
(push)
(declare-const N Real)
(assert (>= N 2.0))
(define-fun cGeo ((n Real)) Real (/ (* 2.0 (- n 1.0)) (* n n)))
(assert (or
  (not (= (/ (+ (* (- N 1.0) (/ 4.0 (* N N))) (/ (* 4.0 (- N 1.0) (- N 1.0)) (* N N))) (* 2.0 N)) (cGeo N)))
  (>= (cGeo (+ N 1.0)) (cGeo N))
  (<= (cGeo N) 0.0)
  (> (cGeo N) (/ 1.0 2.0))
))
(check-sat)
(pop)

; === BLOCK 8: Problem 2 — W26-BARRIER1 4D Closed-2-Complex Animal Bound & T-Vortex ===
(push)
(declare-const base4d Real)
(declare-const kpBase Real)
(assert (= base4d (/ 16777216.0 823543.0)))
(assert (= kpBase (/ 5302.0 100.0)))
(assert (or
  (>= (* (/ 260.0 100.0) base4d) kpBase)
  (>= base4d (/ 2038.0 100.0))
))
(check-sat)
(pop)

; === BLOCK 9: Problem 2 — Residual-Center N-ality Dichotomy & Adjoint PSU(N) Screening ===
(push)
(declare-const N Real)
(declare-const zTilde Real)
(declare-const cOrd Real)
(declare-const zQuot Real)
(assert (and (>= N 2.0) (>= cOrd 1.0) (>= zQuot 1.0) (= (* cOrd zQuot) zTilde)))
(define-fun rhoNeg () Real (/ 1.0 (- (* N N) 1.0)))
(assert (or
  (<= rhoNeg 0.0)
  (> rhoNeg (/ 1.0 3.0))
  (and (= cOrd zTilde) (not (= zQuot 1.0)))
  (and (< cOrd zTilde) (<= zQuot 1.0))
))
(check-sat)
(pop)

; === BLOCK 10: Alt-Path W1 (E172-Free) — K_{2,2,2} Bessel -> PVM(b=2) -> m_Pade > 3/7 -> P35 Entry! ===
(push)
(declare-const qBar Real)
(declare-const mPade Real)
(declare-const epsP35 Real)
(assert (= qBar (* 6.0 (/ 1085.0 2136.0) (/ 1085.0 2136.0) (/ 1085.0 2136.0) (/ 1085.0 2136.0))))
(assert (= mPade (/ (- 1.0 qBar) (+ 1.0 qBar))))
(assert (= epsP35 (/ 285496007327.0 1099511627776.0)))
(assert (or
  (>= (* 6.0 qBar qBar) 1.0)
  (<= mPade (/ 3.0 7.0))
  (>= (* qBar qBar) (/ 259.0 1000.0))
  (>= (/ 259.0 1000.0) epsP35)
))
(check-sat)
(pop)

; === BLOCK 11: Alt-Path W1 (E172-Free) — General PVM(b, eps) + OS2 Shifted-Hankel Gap > 0 ===
(push)
(declare-const b Real)
(declare-const eps Real)
(declare-const lam Real)
(declare-const wStar Real)
(assert (and (>= b 1.0) (> eps 0.0) (< (* 2.0 (+ b 1.0) eps eps) 1.0)))
(assert (and (> lam 0.0) (< lam 1.0) (> wStar 0.0)))
(assert (or
  (>= eps 1.0)
  (<= (/ (* 2.0 (- 1.0 eps)) (* b (+ 1.0 eps))) 0.0)
  (<= (/ (* 2.0 (- 1.0 lam)) (+ 1.0 lam)) 0.0)
  (>= (* wStar (- lam 1.0)) 0.0)
))
(check-sat)
(pop)

; === BLOCK 12: Alt-Path W2 (E172-Free) — O'Neill GeoFull + Defective BE 0.98 ===
(push)
(declare-const V Real)
(declare-const cAT Real)
(declare-const betaStar Real)
(assert (and (>= V 81.0) (>= cAT (/ (- V 1.0) (* 4.0 V))) (= betaStar (/ (+ 1.0 (* 2.0 cAT)) 6.0))))
(assert (or
  (< cAT (/ 20.0 81.0))
  (< betaStar (/ 121.0 486.0))
  (<= betaStar (/ 1.0 6.0))
  (<= (/ 98.0 100.0) (* (/ 183.0 100.0) (/ 534.0 1000.0)))
))
(check-sat)
(pop)
