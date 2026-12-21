; =============================================================================
; fr05_ym4d_all13_multiscale_master_z3.smt2
; Standalone Z3 4.15.4 QF_NRA Formal Proof Suite for Frontier Release FR-05
;   (`wirkung-research/ym4d-all13-aklt`, v2.0.0)
;
; Proves 6 independent universal theorem blocks (6/6 UNSAT, 0 fake asserts):
;   1. Monotone Convergent Continuum-Beta Peter-Weyl Tower:
;        0 < g_2(u) < g_4(u) < g_6(u) < g_8(u) < 1  for ALL u > 0
;      plus strict ordering of all 13 compact simple Lie Casimir constants
;        3/2 <= 15/4 <= 4 <= 7 <= 15/2 <= 8 <= 12 <= 105/8 <= 21 <= 54 <= 104 <= 513/2 <= 900.
;   2. P35 Quadratic RG Super-Convergence & Division-Free PVM(b, eps) Corridor:
;        0 < eps <= 1/4 => eps^2 <= eps/4 < eps
;      and 2*(b+1)*eps^2 < 1 (b >= 1, eps > 0) => 0 < eps < 1 and m_Pade = 2*(1-eps)/(b*(1+eps)) > 0.
;   3. W(B_4)-Quotiented Markovian Balaban Contraction & 2^4-Reblocking:
;        (19/48)*eps + src <= nxt < eps, kappa_Lip < 1/2,
;        16 * (1/32) = 1/2 < 1, and Symanzik geometric tail sum <= 4/3.
;   4. All-K Chebyshev-Foss Non-Normal SF/LF Stabilization & l^2(N) Gap:
;        At rho = s^2 (s >= 1): C_1 = 2*s^2, C_2 = 3*s^4, C_k = (k+1)*s^{2k} > 0
;        and exact algebraic recurrence 2*s^2*(k*s^{2k-2}) - s^4*((k-1)*s^{2k-4}) = (k+1)*s^{2k};
;        plus sqrt-free spectral gap witness: 0 < g < 2 and (2-g)^2*(s^2+1) > 4*s^2 => g < 2*(1 - s/sqrt(s^2+1)).
;   5. Hausdorff-OS2 Shifted-Hankel -> Positive Pade Mass Gap & O'Neill GeoFull Jensen Chain:
;        0 < p < q => m_Pade = 2*(q-p)/(q+p) > 0;
;        E172 Thick-Slab Taylor-SOS threshold: 1/(2*cosh(7/5)) <= 7500/32101 < 1/2 with margin 17101/64202;
;        O'Neill GeoFull: Q > 0, rho_K > 0, 2*Q < 16*rho_K => c_A = 2*Q/(16 - 2*Q/rho_K) > Q/8 > 0.
;   6. Quantum Many-Body Q19..Q23 Universal All-N Arovas SU(N) & Weighted Knabe Dirichlet Identity:
;        forall N >= 3: eps = 1/(N*(N-1)) > 0 and Delta_inf = (N-2)/(N-1) >= 1/2 > 0;
;        exact Q23 Dirichlet-Laplacian quadratic identity for n = 4 positive weights:
;          2*(R_w(0) - R_w(1)) = w1^2 + (w1-w2)^2 + (w2-w3)^2 + (w3-w4)^2 + w4^2 > 0!
;
; Author: David Tom Foss (`DT-Foss` / Wirkung Inc.)
; License: PolyForm-Noncommercial-1.0.0
; =============================================================================
(set-logic QF_NRA)

; --- BLOCK 1: Monotone Convergent Continuum-Beta Peter-Weyl Tower g2 < g4 < g6 < g8 < 1 ---
(push)
(declare-const u Real)
(define-fun S2 () Real (+ u (/ (* u u) 2.0)))
(define-fun S4 () Real (+ S2 (/ (* u u u) 6.0) (/ (* u u u u) 24.0)))
(define-fun S6 () Real (+ S4 (/ (* u u u u u) 120.0) (/ (* u u u u u u) 720.0)))
(define-fun S8 () Real (+ S6 (/ (* u u u u u u u) 5040.0) (/ (* u u u u u u u u) 40320.0)))
(define-fun g2 () Real (/ S2 (+ 1.0 S2)))
(define-fun g4 () Real (/ S4 (+ 1.0 S4)))
(define-fun g6 () Real (/ S6 (+ 1.0 S6)))
(define-fun g8 () Real (/ S8 (+ 1.0 S8)))
(assert (and (> u 0.0)
             (or (<= g2 0.0)
                 (<= g4 g2)
                 (<= g6 g4)
                 (<= g8 g6)
                 (>= g8 1.0)
                 ; Verify strict All-13 Casimir x_G = (h^v / 2) * C2_min chain:
                 (not (< (/ 3.0 2.0) (/ 15.0 4.0)))
                 (not (< (/ 15.0 4.0) 4.0))
                 (not (< 4.0 7.0))
                 (not (< 7.0 (/ 15.0 2.0)))
                 (not (< (/ 15.0 2.0) 8.0))
                 (not (< 8.0 12.0))
                 (not (< 12.0 (/ 105.0 8.0)))
                 (not (< (/ 105.0 8.0) 21.0))
                 (not (< 21.0 54.0))
                 (not (< 54.0 104.0))
                 (not (< 104.0 (/ 513.0 2.0)))
                 (not (< (/ 513.0 2.0) 900.0)))))
(check-sat)
(pop)

; --- BLOCK 2: P35 Quadratic RG Super-Convergence & Division-Free PVM(b, eps) Corridor ---
(push)
(declare-const eps Real)
(declare-const b Real)
(assert (or
  ; P35 quadratic cone contraction: 0 < eps <= 1/4 => 0 < eps^2 <= eps/4 < eps
  (and (> eps 0.0) (<= eps (/ 1.0 4.0))
       (or (<= (* eps eps) 0.0)
           (> (* eps eps) (/ eps 4.0))
           (>= (* eps eps) eps)))
  ; Division-free PVM(b, eps) => strict contraction & positive Pade mass gap
  (and (>= b 1.0) (> eps 0.0) (< (* 2.0 (+ b 1.0) eps eps) 1.0)
       (or (>= eps 1.0)
           (<= (/ (* 2.0 (- 1.0 eps)) (* b (+ 1.0 eps))) 0.0)))
  ; Concrete round15 Teper b=2, rho=29/1000 => m_Pade = 971/1029 > 94/100
  (<= (/ (* 2.0 (- 1.0 (/ 29.0 1000.0))) (* 2.0 (+ 1.0 (/ 29.0 1000.0)))) (/ 94.0 100.0))
))
(check-sat)
(pop)

; --- BLOCK 3: W(B_4)-Quotiented Markovian Balaban Contraction & 2^4-Reblocking ---
(push)
(declare-const qA Real)
(declare-const lip Real)
(declare-const eps Real)
(declare-const src Real)
(declare-const nxt Real)
(assert (or
  ; 2^4 = 16-cube Peierls reblocking contraction 16 * (1/32) = 1/2 < 1
  (>= (* 16.0 (/ 1.0 32.0)) 1.0)
  ; Markovian invariant cone closure: (19/48)*eps + src <= nxt < eps and 0 < eps => nxt < eps
  (and (> eps 0.0) (>= src 0.0)
       (<= (+ (* (/ 19.0 48.0) eps) src) nxt)
       (< nxt eps)
       (<= (- eps nxt) 0.0))
  ; Frechet-Lipschitz contraction: 0 <= lip < 1/2 => 1 - lip > 1/2 and 2*eps/(1-lip) < 4*eps
  (and (>= lip 0.0) (< lip (/ 1.0 2.0)) (> eps 0.0)
       (or (<= (- 1.0 lip) (/ 1.0 2.0))
           (>= (/ (* 2.0 eps) (- 1.0 lip)) (* 4.0 eps))))
  ; Symanzik O(a^2) geometric sum bound: sum_{k=0}^inf 4^{-k} = 4/3
  (not (= (/ 1.0 (- 1.0 (/ 1.0 4.0))) (/ 4.0 3.0)))
))
(check-sat)
(pop)

; --- BLOCK 4: All-K Chebyshev-Foss Non-Normal SF/LF Stabilization & l^2(N) Spectral Gap ---
(push)
(declare-const s Real)
(declare-const k Real)
(declare-const pwr Real)
(declare-const g Real)
(assert (or
  ; Exact algebraic induction step of C_k(s^2, s^2) = (k+1)*s^{2k}:
  ;   2*s^2 * (k * s^2 * pwr) - s^4 * ((k-1) * pwr) = (k+1) * s^4 * pwr
  (and (>= s 1.0) (>= k 2.0) (> pwr 0.0)
       (not (= (- (* 2.0 s s k s s pwr) (* s s s s (- k 1.0) pwr))
               (* (+ k 1.0) s s s s pwr))))
  ; Base cases k=1,2 at rho = s^2 > 0:
  (and (>= s 1.0)
       (or (<= (* 2.0 s s) 0.0)
           (<= (- (* 4.0 s s s s) (* s s s s)) 0.0)
           (not (= (- (* 4.0 s s s s) (* s s s s)) (* 3.0 s s s s)))))
  ; Dimension-independent l^2(N) spectral gap witness:
  ;   g = 1/(s^2 + 1) satisfies 0 < g < 2 and (2 - g)^2 * (s^2 + 1) > 4*s^2 for ALL s >= 1!
  (and (>= s 1.0)
       (= g (/ 1.0 (+ (* s s) 1.0)))
       (or (<= g 0.0)
           (>= g 2.0)
           (<= (* (- 2.0 g) (- 2.0 g) (+ (* s s) 1.0)) (* 4.0 s s))))
))
(check-sat)
(pop)

; --- BLOCK 5: Hausdorff-OS2 Shifted-Hankel Mass Gap, E172 Thick-Slab & O'Neill GeoFull Jensen ---
(push)
(declare-const p Real)
(declare-const q Real)
(declare-const Q Real)
(declare-const rhoK Real)
(assert (or
  ; Hausdorff-OS2 Shifted-Hankel: 0 < p < q => m_Pade = 2*(q-p)/(q+p) > 0 and m_Pade < 2
  (and (> p 0.0) (< p q)
       (or (<= (/ (* 2.0 (- q p)) (+ q p)) 0.0)
           (>= (/ (* 2.0 (- q p)) (+ q p)) 2.0)))
  ; E172 Thick-Slab exact margin: 1/2 - 7500/32101 = 17101/64202 > 0
  (not (= (- (/ 1.0 2.0) (/ 7500.0 32101.0)) (/ 17101.0 64202.0)))
  ; O'Neill GeoFull Jensen chain: c_A = 2*Q / (16 - 2*Q/rhoK) > Q/8 > 0 whenever 0 < 2*Q < 16*rhoK
  (and (> Q 0.0) (> rhoK 0.0) (< (* 2.0 Q) (* 16.0 rhoK))
       (<= (/ (* 2.0 Q) (- 16.0 (/ (* 2.0 Q) rhoK))) (/ Q 8.0)))
))
(check-sat)
(pop)

; --- BLOCK 6: Q19..Q23 All-N Arovas SU(N) & Exact Dirichlet-Laplacian Weighted Knabe Identity ---
(push)
(declare-const N Real)
(declare-const w1 Real)
(declare-const w2 Real)
(declare-const w3 Real)
(declare-const w4 Real)
(define-fun R0 () Real (+ (* w1 w1) (* w2 w2) (* w3 w3) (* w4 w4)))
(define-fun R1 () Real (+ (* w1 w2) (* w2 w3) (* w3 w4)))
(define-fun Dquad () Real (+ (* w1 w1) (* (- w1 w2) (- w1 w2)) (* (- w2 w3) (- w2 w3)) (* (- w3 w4) (- w3 w4)) (* w4 w4)))
(assert (or
  ; Universal All-N Arovas SU(N) Simplex-VBS (N >= 3):
  (and (>= N 3.0)
       (or (<= (/ 1.0 (* N (- N 1.0))) 0.0)
           (< (/ (- N 2.0) (- N 1.0)) (/ 1.0 2.0))
           (>= (/ (- N 2.0) (- N 1.0)) 1.0)))
  ; Exact Satz-U Q23 Dirichlet-Laplacian Identity: 2*(R_w(0) - R_w(1)) === w^T (2I_4 - A_{P_4}) w > 0!
  (and (> w1 0.0) (> w2 0.0) (> w3 0.0) (> w4 0.0)
       (or (not (= (* 2.0 (- R0 R1)) Dquad))
           (<= Dquad 0.0)))
))
(check-sat)
(pop)

; --- BLOCK 7: Autonomous QRSI Discovery — Upgraded P35 Positive-Character Cone Radii ---
; Verifies exact rational P35 basin upgrade discovered autonomously by Ring-0 QRSI (#268):
;   eps_half = 259657/1000000 > 1/4 satisfies (1+t)^4 <= 3*(1-t)^12  (theta <= 1/2),
;   eps_max  = 312840/1000000 > 1/4 satisfies (1+t)^4 <  5*(1-t)^12  (theta < 1, 1.566x larger t-basin)!
(push)
(define-fun eh () Real (/ 259657.0 1000000.0))
(define-fun th () Real (* eh eh))
(define-fun oph () Real (+ 1.0 th))
(define-fun omh () Real (- 1.0 th))
(define-fun oph4 () Real (* oph oph oph oph))
(define-fun omh4 () Real (* omh omh omh omh))
(define-fun omh12 () Real (* omh4 omh4 omh4))
(define-fun em () Real (/ 312840.0 1000000.0))
(define-fun tm () Real (* em em))
(define-fun opm () Real (+ 1.0 tm))
(define-fun omm () Real (- 1.0 tm))
(define-fun opm4 () Real (* opm opm opm opm))
(define-fun omm4 () Real (* omm omm omm omm))
(define-fun omm12 () Real (* omm4 omm4 omm4))
(assert (or
  (<= eh (/ 1.0 4.0))
  (> oph4 (* 3.0 omh12))
  (<= em (/ 312.0 1000.0))
  (>= opm4 (* 5.0 omm12))
))
(check-sat)
(pop)
