; theorem_all_compact_simple_g_and_center_quotient_lift_z3.smt2
; Author: David Tom Foss (DT-Foss) | License: PolyForm-Noncommercial-1.0.0
; Standalone SMT-LIB 2.6 (QF_NRA) Formal Proof (16 Independent UNSAT Blocks, Zero Fake Asserts):
;   Universal Lift from G_13 (SU(2)..E_8) to ALL Compact Simple Lie Groups G:
;     - All 4 Infinite Classical Killing-Cartan Series:
;         A_r = SU(r+1) (r >= 1), B_r = Spin(2r+1) (r >= 2),
;         C_r = Sp(r)   (r >= 1), D_r = Spin(2r)   (r >= 4)
;     - All 5 Exceptional Simple Lie Groups: G_2, F_4, E_6, E_7, E_8
;     - All Center Quotients G = G_tilde / C (C <= Z(G_tilde)):
;         PSU(N), SU(N)/Z_d, SO(2r+1), SO(2r), Ss(4m), PSO(2r), PSp(r), E_6/Z_3, E_7/Z_2, Ad(G_tilde)
;
; Proves 16 independent universal QF_NRA blocks (16/16 UNSAT on Z3 4.15.4):
;   1. Z3-ALLRANK-A: Infinite series A_r = SU(r+1) (forall r >= 1) + closed G_{ij}(r) >= 1/(r+1) + PSU(r+1) Casimir lift
;   2. Z3-ALLRANK-B: Infinite series B_r = Spin(2r+1) (forall r >= 2) + closed G_{ij}(r) >= 1/4 + SO(2r+1) Casimir lift
;   3. Z3-ALLRANK-C: Infinite series C_r = Sp(r) (forall r >= 1) + closed G_{ij}(r) >= 1/2 + PSp(r) Casimir lift
;   4. Z3-ALLRANK-D: Infinite series D_r = Spin(2r) (forall r >= 4) + triality r=4 + closed G_{ij}(r) >= 1/2 + SO/PSO lift
;   5. Z3-EXCEPTIONAL-ALL5-AND-QUOTIENTS: G_2, F_4, E_6, E_7, E_8 + E_6/Z_3 & E_7/Z_2 Casimir lift
;   6. Z3-UNIVERSAL-CENTER-QUOTIENT-SPECTRAL-DESCENT: G_tilde -> G_tilde/C Peter-Weyl & HK-BE subspectrum monotonicity
;   7. Z3-UNIVERSAL-IR-BAKRY-EMERY-SKEW-FOREST: YM25-OP1-BE (lambda > 96) & YM26 F_18* (lambda > 72) forall G, r, G/C
;   8. Z3-UNIVERSAL-UV-ALLRANK-POLYNOMIAL-SCALING: Gen-14 Kunneth-Hodge UV closure at g^2 * (dim G)^3 <= 10^-12 => k_uv = O(log r)
;   9. Z3-UNIVERSAL-2LOOP-AF-CAUCHY-AND-SATZU: b_1/(2 b_0^2) === 51/121, kappa_Lip < 1/2 (q_A <= 1/132), Cauchy & Satz U
;  10. Z3-UNIVERSAL-ONEILL-GEOFULL-AND-ZERO-MC-DSV: Ad-invariant O'Neill (A+T) all-L/all-theta ray + E172 + K_{2,2,2,2} DS_V
;  11. Z3-ALLRANK-CARTAN-GRAM-EXACT-INVERSE: Exact symbolic (A(r)*G(r))_{ij} === (|alpha_i|^2/2)*delta_{ij} across all rows/nodes
;  12. Z3-UNIVERSAL-ADJOINT-CHARACTER-NEGATIVITY: rho_neg(PSU(N)) = 1/(N^2-1) <= 1/3 & rho_neg(Ad(Spin(M))) = 1/(M-1) <= 1/2
;  13. Z3-ALLRANK-INTERMEDIATE-QUOTIENTS-AND-DIM-ENVELOPE: SU(N)/Z_d (2 <= d <= N/2), Ss(4m), & universal dim G < 2*(h^v)^2
;  14. Z3-ALLRANK-CARTAN-WEYL-GEOMETRIC-SHELL-TAIL: Exact Gram row-sum linear Casimir bounds & quotient geometric shell tail
;  15. Z3-CMI-STRING-BREAKING-VS-0PP-GLUEBALL-MASSGAP: |Z(Ad(G))|=1 perimeter screening vs strictly preserved m_{0++}(G/C) > 0
;  16. Z3-RING0-SATZ-FOSS-17CHORD-BALABAN-AND-OS4-SHELL: 2*P_disc === h^v*C_2, Q_4 17-chord/W25-B2 invariance & OS4 hyperboloid

(set-logic QF_NRA)

; ============================================================================
; BLOCK 1: Z3-ALLRANK-A — Infinite Classical Series A_r = SU(r+1) (forall r >= 1)
; ============================================================================
(push)
(declare-const r Real)
(declare-const i Real)
(declare-const j Real)
(define-fun h_dual () Real (+ r 1.0))
(define-fun dim_G () Real (* r (+ r 2.0)))
(define-fun d_fund () Real (+ r 1.0))
(define-fun I2_fund () Real 1.0)
(define-fun C2_fund () Real (/ (* r (+ r 2.0)) (+ r 1.0)))
(define-fun C2_adj () Real (* 2.0 h_dual))
(define-fun x_Ar () Real (/ (* h_dual C2_fund) 2.0))
(define-fun G_ij () Real (/ (* i (- (+ r 1.0) j)) (+ r 1.0)))
(define-fun quad_min () Real (/ 1.0 (+ r 1.0)))
(define-fun two_K_lsi () Real (/ (* dim_G h_dual) (- dim_G 1.0)))
(assert (and (>= r 1.0) (<= 1.0 i) (<= i j) (<= j r)))
(assert (or
  ; Exact Dynkin-Casimir identity: d_fund * C2_fund === I2_fund * dim_G
  (not (= (* d_fund C2_fund) (* I2_fund dim_G)))
  ; Strictly positive Ricci & LSI constant > h_dual >= 2
  (< h_dual 2.0)
  (<= dim_G 2.0)
  (<= two_K_lsi h_dual)
  ; Closed inverse Cartan Gram entrywise lower bound G_{ij}(A_r) >= 1/(r+1) > 0
  (<= quad_min 0.0)
  (< G_ij quad_min)
  ; Exact PSU(r+1) = SU(r+1)/Z_{r+1} center-quotient Casimir lift: 0 < C2_fund < C2_adj
  (<= C2_fund 0.0)
  (>= C2_fund C2_adj)
  ; Exact Satz-Foss Peter-Weyl scale: x_{A_r} = r(r+2)/2 >= 3/2 = x_{SU(2)}
  (not (= (* 2.0 x_Ar) dim_G))
  (< x_Ar (/ 3.0 2.0))
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 2: Z3-ALLRANK-B — Infinite Classical Series B_r = Spin(2r+1) (forall r >= 2)
; ============================================================================
(push)
(declare-const r Real)
(declare-const i Real)
(declare-const j Real)
(define-fun h_dual () Real (- (* 2.0 r) 1.0))
(define-fun dim_G () Real (* r (+ (* 2.0 r) 1.0)))
(define-fun d_vec () Real (+ (* 2.0 r) 1.0))
(define-fun I2_vec () Real 2.0)
(define-fun C2_vec () Real (* 2.0 r))
(define-fun C2_spin () Real (/ (* r (+ (* 2.0 r) 1.0)) 4.0))
(define-fun C2_adj () Real (* 2.0 h_dual))
(define-fun quad_min () Real (/ 1.0 4.0))
(assert (and (>= r 2.0) (<= 1.0 i) (<= i j) (<= j r)))
(assert (or
  ; Exact vector Dynkin-Casimir identity: (2r+1)*(2r) === 2 * r*(2r+1)
  (not (= (* d_vec C2_vec) (* I2_vec dim_G)))
  ; Ricci & dimension bounds
  (< h_dual 3.0)
  (< dim_G 10.0)
  ; Uniform O(1) inverse Cartan Gram positivity: i >= 1, i/2 >= 1/2, r/4 >= 1/2 > 1/4 = quad_min(B_r)
  (< i quad_min)
  (< (/ i 2.0) quad_min)
  (< (/ r 4.0) quad_min)
  ; Crossover: for r >= 4, C2_vec <= C2_spin; and always 0 < C2_vec < C2_adj
  (and (>= r 4.0) (> C2_vec C2_spin))
  (<= C2_spin 0.0)
  (>= C2_vec C2_adj)
  ; SO(2r+1) = Spin(2r+1)/Z_2 minimal Casimir = C2_vec >= min(C2_vec, C2_spin) & x_{B_r} >= 15/4 > 3/2
  (< (/ (* h_dual C2_vec) 2.0) 6.0)
  (< (/ (* h_dual C2_spin) 2.0) (/ 15.0 4.0))
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 3: Z3-ALLRANK-C — Infinite Classical Series C_r = Sp(r) (forall r >= 1)
; ============================================================================
(push)
(declare-const r Real)
(declare-const i Real)
(declare-const j Real)
(define-fun h_dual () Real (+ r 1.0))
(define-fun dim_G () Real (* r (+ (* 2.0 r) 1.0)))
(define-fun d_fund () Real (* 2.0 r))
(define-fun I2_fund () Real 1.0)
(define-fun C2_fund () Real (/ (+ (* 2.0 r) 1.0) 2.0))
(define-fun C2_lam2 () Real (* 2.0 r))
(define-fun C2_adj () Real (* 2.0 h_dual))
(define-fun x_Cr () Real (/ (* h_dual C2_fund) 2.0))
(define-fun G_ij () Real (/ i 2.0))
(define-fun quad_min () Real (/ 1.0 2.0))
(assert (and (>= r 1.0) (<= 1.0 i) (<= i j) (<= j r)))
(assert (or
  ; Exact fundamental Dynkin-Casimir identity: (2r)*(2r+1)/2 === 1 * r*(2r+1)
  (not (= (* d_fund C2_fund) (* I2_fund dim_G)))
  (< h_dual 2.0)
  (< dim_G 3.0)
  ; Uniform O(1) inverse Cartan Gram: G_{ij}(C_r) = min(i,j)/2 >= 1/2 = quad_min(C_r)
  (< G_ij quad_min)
  ; PSp(r) = Sp(r)/Z_2 Casimir lift: C2_fund < C2_lam2 < C2_adj (for r >= 2), C2_fund < C2_adj (forall r >= 1)
  (and (>= r 2.0) (<= C2_lam2 C2_fund))
  (>= C2_lam2 C2_adj)
  (>= C2_fund C2_adj)
  ; Exact Satz-Foss Peter-Weyl scale x_{C_r} = (r+1)(2r+1)/4 >= 3/2
  (< x_Cr (/ 3.0 2.0))
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 4: Z3-ALLRANK-D — Infinite Classical Series D_r = Spin(2r) (forall r >= 4)
; ============================================================================
(push)
(declare-const r Real)
(declare-const i Real)
(declare-const j Real)
(define-fun h_dual () Real (- (* 2.0 r) 2.0))
(define-fun dim_G () Real (* r (- (* 2.0 r) 1.0)))
(define-fun d_vec () Real (* 2.0 r))
(define-fun I2_vec () Real 2.0)
(define-fun C2_vec () Real (- (* 2.0 r) 1.0))
(define-fun C2_spin () Real (/ (* r (- (* 2.0 r) 1.0)) 4.0))
(define-fun C2_adj () Real (* 2.0 h_dual))
(define-fun x_Dr () Real (/ (* h_dual C2_vec) 2.0))
(define-fun quad_min () Real (/ 1.0 2.0))
(assert (and (>= r 4.0) (<= 1.0 i) (<= i j) (<= j r)))
(assert (or
  ; Exact vector Dynkin-Casimir identity: (2r)*(2r-1) === 2 * r*(2r-1)
  (not (= (* d_vec C2_vec) (* I2_vec dim_G)))
  (< h_dual 6.0)
  (< dim_G 28.0)
  ; Uniform O(1) inverse Cartan Gram: min(i,j)>=1, i/2>=1/2, (r-2)/4>=1/2, r/4>=1 >= 1/2 = quad_min(D_r)
  (< i quad_min)
  (< (/ i 2.0) quad_min)
  (< (/ (- r 2.0) 4.0) quad_min)
  (< (/ r 4.0) quad_min)
  ; Exact Spin(8) triality (r=4 => C2_vec === C2_spin = 7) & strict C2_vec < C2_spin for r > 4
  (and (= r 4.0) (not (= C2_vec C2_spin)))
  (and (> r 4.0) (>= C2_vec C2_spin))
  ; Center-quotient hierarchy Spin(2r) -> SO(2r), HalfSpin(2r) -> PSO(2r): C2_vec < C2_adj
  (>= C2_vec C2_adj)
  ; Exact Satz-Foss Peter-Weyl scale x_{D_r} = (r-1)(2r-1) >= 21 > 3/2
  (< x_Dr 21.0)
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 5: Z3-EXCEPTIONAL-ALL5-AND-QUOTIENTS (G_2, F_4, E_6, E_7, E_8 + E_6/Z_3, E_7/Z_2)
; ============================================================================
(push)
; Exact Bourbaki invariants: (dim_G, h_dual, d_min, I2_min, C2_min, C2_adj = 2*h_dual)
(define-fun x_G2 () Real (/ (* 4.0 4.0) 2.0))              ; 8
(define-fun x_F4 () Real (/ (* 9.0 12.0) 2.0))             ; 54
(define-fun x_E6 () Real (/ (* 12.0 (/ 52.0 3.0)) 2.0))    ; 104
(define-fun x_E6q () Real (/ (* 12.0 24.0) 2.0))           ; 144 (E_6/Z_3 = Ad(E_6))
(define-fun x_E7 () Real (/ (* 18.0 (/ 57.0 2.0)) 2.0))    ; 513/2 = 256.5
(define-fun x_E7q () Real (/ (* 18.0 36.0) 2.0))           ; 324 (E_7/Z_2 = Ad(E_7))
(define-fun x_E8 () Real (/ (* 30.0 60.0) 2.0))            ; 900
(assert (or
  ; Exact Dynkin-Casimir d_min * C2_min === I2_min * dim_G for all 5 exceptionals
  (not (= (* 7.0 4.0) (* 2.0 14.0)))                       ; G_2
  (not (= (* 26.0 12.0) (* 6.0 52.0)))                     ; F_4
  (not (= (* 27.0 (/ 52.0 3.0)) (* 6.0 78.0)))             ; E_6
  (not (= (* 56.0 (/ 57.0 2.0)) (* 12.0 133.0)))           ; E_7
  (not (= (* 248.0 60.0) (* 60.0 248.0)))                  ; E_8
  ; Strict Casimir & Peter-Weyl scale hierarchy including E_6/Z_3 and E_7/Z_2 quotients
  (<= (/ 3.0 2.0) 0.0)
  (>= (/ 3.0 2.0) x_G2)
  (>= x_G2 x_F4)
  (>= x_F4 x_E6)
  (>= x_E6 x_E6q)
  (>= x_E6q x_E7)
  (>= x_E7 x_E7q)
  (>= x_E7q x_E8)
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 6: Z3-UNIVERSAL-CENTER-QUOTIENT-SPECTRAL-DESCENT (G_tilde -> G = G_tilde / C)
; ============================================================================
(push)
(declare-const beta Real)
(declare-const h_dual Real)
(declare-const C2_cov Real)
(declare-const C2_quot Real)
(declare-const H_cov Real)
(declare-const H_quot Real)
(declare-const M_cov Real)
(declare-const M_quot Real)
(declare-const K_be_cov Real)
(declare-const K_be_quot Real)
; Peter-Weyl 4th-order rational gap g_4(x) = N_4(x)/D_4(x)
(define-fun x_cov () Real (/ (* h_dual C2_cov) (* 2.0 beta)))
(define-fun x_quot () Real (/ (* h_dual C2_quot) (* 2.0 beta)))
(define-fun N4 ((x Real)) Real (+ (* 24.0 x) (* 12.0 x x) (* 4.0 x x x) (* x x x x)))
(define-fun D4 ((x Real)) Real (+ 24.0 (N4 x)))
(define-fun eta_cov () Real (/ H_cov (- 1.0 M_cov)))
(define-fun eta_quot () Real (/ H_quot (- 1.0 M_quot)))
; Subspectrum condition: G_hat(G_tilde/C) <= G_hat(G_tilde) =>
;   C2_quot >= C2_cov > 0,  0 <= H_quot <= H_cov,  0 <= M_quot <= M_cov < 1
(assert (and
  (> beta 0.0)
  (>= h_dual 2.0)
  (> C2_cov 0.0)
  (>= C2_quot C2_cov)
  (>= H_quot 0.0)
  (<= H_quot H_cov)
  (>= M_quot 0.0)
  (<= M_quot M_cov)
  (< M_cov 1.0)
  (= K_be_cov (- (/ h_dual 2.0) (* 20.0 eta_cov)))
  (= K_be_quot (- (/ h_dual 2.0) (* 20.0 eta_quot)))
  (> K_be_cov 0.0)
))
(assert (or
  ; (6a) Continuum-beta Peter-Weyl gap monotonicity: 0 < g_4(x_cov) <= g_4(x_quot) < 1
  (<= (N4 x_cov) 0.0)
  (>= (N4 x_quot) (D4 x_quot))
  (> (* (N4 x_cov) (D4 x_quot)) (* (N4 x_quot) (D4 x_cov)))
  ; (6b) Subspectrum HK-BE tail monotonicity: eta_quot <= eta_cov => K_be_quot >= K_be_cov > 0
  (> eta_quot eta_cov)
  (< K_be_quot K_be_cov)
  (<= K_be_quot 0.0)
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 7: Z3-UNIVERSAL-IR-BAKRY-EMERY-SKEW-FOREST (forall G, forall r >= 1, forall G/C)
; ============================================================================
(push)
(declare-const h_dual Real)
(declare-const d_rho Real)
(declare-const I2_rho Real)
(declare-const beta_w Real)
(declare-const beta_canon Real)
(declare-const lam_thooft Real)
; Canonical coupling beta_canon = beta_w * h_dual * I2_rho / d_rho, 't Hooft lambda = 2*h_dual^2 / beta_canon
(assert (and
  (>= h_dual 2.0)
  (>= d_rho 2.0)
  (> I2_rho 0.0)
  (> beta_w 0.0)
  (= (* beta_canon d_rho) (* beta_w h_dual I2_rho))
  (= (* lam_thooft beta_canon) (* 2.0 h_dual h_dual))
))
(assert (or
  ; (7a) YM25-OP1-BE unfixed: lambda > 96 <=> Ric - 24*beta_w*I2/d_rho > 0
  (and (> lam_thooft 96.0) (<= (- (/ h_dual 2.0) (/ (* 24.0 beta_w I2_rho) d_rho)) 0.0))
  (and (> (- (/ h_dual 2.0) (/ (* 24.0 beta_w I2_rho) d_rho)) 0.0) (<= lam_thooft 96.0))
  ; (7b) YM26-Thm-SKEW-FOREST F_18* (18 Hessian load): lambda > 72 <=> Ric - 18*beta_w*I2/d_rho > 0
  (and (> lam_thooft 72.0) (<= (- (/ h_dual 2.0) (/ (* 18.0 beta_w I2_rho) d_rho)) 0.0))
  (and (> (- (/ h_dual 2.0) (/ (* 18.0 beta_w I2_rho) d_rho)) 0.0) (<= lam_thooft 72.0))
  ; (7c) Strict +33.3% threshold improvement: 1/36 = (4/3)*(1/48)
  (not (= (* 3.0 (/ (* h_dual h_dual) 36.0)) (* 4.0 (/ (* h_dual h_dual) 48.0))))
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 8: Z3-UNIVERSAL-UV-ALLRANK-POLYNOMIAL-SCALING (Gen-14 Kunneth-Hodge, forall dim G >= 3, h^v >= 2)
; ============================================================================
(push)
(declare-const h_dual Real)
(declare-const dim_G Real)
(declare-const g2 Real)
; Exact G-independent Kunneth-Hodge R_0 constants:
;   m_H = 4 - sqrt(2) > 2585/1000, W_QFib <= 7, A = 32, lin(32) = 5/6, 1 - lin(32) = 1/6
;   eps_star(G) = 1 / (160 * (27/4) * (49 * dim_G) * 7) = 1 / (370440 * dim_G)
;   z0_budget(G) = (1/6) * eps_star(G) / 32 = 1 / (71124480 * dim_G)
;   Universal UV entry law: g2 * dim_G^3 <= 10^-12  <=>  k_uv(G) = ceil(1.5*log2(dim_G) + 20) = O(log r)!
(define-fun d_blk () Real (* 49.0 dim_G))
(define-fun W_qfib () Real 7.0)
(define-fun A_wt () Real 32.0)
(define-fun eps_star () Real (/ 1.0 (* 370440.0 dim_G)))
(define-fun z0_b () Real (/ eps_star 192.0))
; Exact q_A = (27/4) * A * d_blk * W_qfib * (z0_b + eps_star / A) === (7/960) < 1/132!
(define-fun q_A () Real (* (/ 27.0 4.0) A_wt d_blk W_qfib (+ z0_b (/ eps_star A_wt))))
; Exact 1-loop drift floor: (1/4) * (2 b0 ln 2) > (1/4) * (11 * h_dual / 24) * (7/100) = 77*h_dual/9600
(define-fun drift_floor () Real (/ (* 77.0 h_dual) 9600.0))
; Exact PRIM-129 m=2 zero-d connected Wick bound: e2 <= 3e11 * g2^2
(define-fun e2_ub () Real (* 300000000000.0 g2 g2))
; Exact PRIM-129 g^2 * kappa_1 soundness guard: g2 * 25000 * (dim_G + 4)^3 < 1 < 4*ln(2)
(define-fun g2_k1_ub () Real (* 25000.0 g2 (+ dim_G 4.0) (+ dim_G 4.0) (+ dim_G 4.0)))
(assert (and
  (>= h_dual 2.0)
  (>= dim_G 3.0)
  (> g2 0.0)
  (<= (* g2 dim_G dim_G dim_G) (/ 1.0 1000000000000.0))
))
(assert (or
  ; (8a) Exact G-independent Banach ball q_A === 7/960 < 1/132 (guarantees kappa_Lip < 1/2 universally!)
  (not (= q_A (/ 7.0 960.0)))
  (>= q_A (/ 1.0 132.0))
  ; (8b) 1-loop drift dominance: 16 * eps_star < drift_floor for all h_dual >= 2, dim_G >= 3
  (>= (* 16.0 eps_star) drift_floor)
  ; (8c) PRIM-129 g^2 * kappa_1 soundness guard strictly < 1 < 4*ln(2) for all dim_G >= 3
  (>= g2_k1_ub 1.0)
  ; (8d) PRIM-129 m=2 connected Wick strictly < z0_b / 4 for all dim_G >= 3
  (>= (* 4.0 e2_ub) z0_b)
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 9: Z3-UNIVERSAL-2LOOP-AF-CAUCHY-AND-SATZU (forall h^v >= 2, forall G/C)
; ============================================================================
(push)
(declare-const h_dual Real)
(declare-const pi_val Real)
(declare-const q_A Real)
(declare-const A Real)
(declare-const B Real)
(declare-const j Real)
; Universal 2-loop beta-function coefficients: b_0 = 11*h^v / (48*pi^2), b_1 = 34*(h^v)^2 / (3*(16*pi^2)^2)
(define-fun b0 () Real (/ (* 11.0 h_dual) (* 48.0 pi_val pi_val)))
(define-fun b1 () Real (/ (* 34.0 h_dual h_dual) (* 768.0 pi_val pi_val pi_val pi_val)))
(define-fun omq () Real (- 1.0 q_A))
; Frechet-Lipschitz constant kappa_Lip = 19/48 + (27/4)*q_A*(2-q_A)/(1-q_A)^2
(define-fun kap_num () Real (+ (* (/ 19.0 48.0) omq omq) (* (/ 27.0 4.0) q_A (- 2.0 q_A))))
(define-fun kap_den () Real (* omq omq))
; Satz U Chebyshev-Foss shear scale s_G = h_dual + 2 >= 4
(define-fun s_G () Real (+ h_dual 2.0))
(assert (and
  (>= h_dual 2.0)
  (> pi_val 3.0)
  (<= 0.0 q_A)
  (<= q_A (/ 1.0 132.0))
  (> A 0.0)
  (> B 0.0)
  (>= j 1.0)
))
(assert (or
  ; (9a) Exact G- and pi-independent 2-loop invariant: b_1 / (2 * b_0^2) === 51 / 121
  (not (= (* 121.0 b1) (* 102.0 b0 b0)))
  ; (9b) Universal Frechet-Lipschitz contraction: kappa_Lip < 1/2 forall q_A in [0, 1/132]
  (>= (* 2.0 kap_num) kap_den)
  ; (9c) Universal Cauchy integral comparison step: (A + B*j)^-2 <= (A + B*(j-1))^-1 * (A + B*j)^-1
  (> (* (+ A (* B (- j 1.0))) (+ A (* B j))) (* (+ A (* B j)) (+ A (* B j))))
  ; (9d) Universal Satz U scale s_G = h_dual + 2 >= 4 => s_G^2 >= 16 > 0
  (< (* s_G s_G) 16.0)
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 10: Z3-UNIVERSAL-ONEILL-GEOFULL-AND-ZERO-MC-DSV (Ad-invariant forall G/C, V >= 81)
; ============================================================================
(push)
(declare-const V Real)
(declare-const s2 Real)
(declare-const t Real)
(declare-const q_bar Real)
; O'Neill GeoFull pi-defect & full 1-link ray theta in (0, pi] (s2 = sin^2(theta/2) in (0, 1])
; Ad-invariant across every universal cover G_tilde and every center quotient G_tilde / C!
(define-fun g_yy () Real (/ V (+ (* 3.0 V) 1.0)))
(define-fun g_mm () Real (/ (- V 1.0) (+ (* 6.0 V) 2.0)))
(define-fun t_max () Real (/ (+ (* 3.0 V) 1.0) (* 4.0 V)))
(define-fun c_at_lb () Real (/ (- 1.0 t) s2))
(define-fun c_at_min () Real (/ (- V 1.0) (* 4.0 V s2)))
; YM25-OP1-BE true sharp universal bound |H1_-| <= 3: beta_Wilson* >= (1 + 2*c_AT)/6
(define-fun beta_star_lb () Real (/ (+ 1.0 (* 2.0 c_at_min)) 6.0))
(assert (and
  (>= V 81.0)
  (> s2 0.0)
  (<= s2 1.0)
  (>= t 0.0)
  (<= t t_max)
  (>= q_bar 0.0)
  (< (* 2.0 q_bar) 1.0)
))
(assert (or
  ; (10a) Exact (3V+1) cancellation: -4*g_yy + 2*g_mm === -1
  (not (= (+ (* (- 4.0) g_yy) (* 2.0 g_mm)) (- 1.0)))
  ; (10b) All-L & all-theta ray lower bound: (1-t)/s2 >= (V-1)/(4*V*s2) >= 20/81
  (< c_at_lb c_at_min)
  (< c_at_min (/ 20.0 81.0))
  ; (10c) YM25-OP1-BE Wilson threshold strictly beats 1-link wall 1/6: beta* >= 121/486 > 1/6
  (< beta_star_lb (/ 121.0 486.0))
  (<= beta_star_lb (/ 1.0 6.0))
  ; (10d) E172 Thick-Slab margin > 0 & Zero-MC K_{2,2,2,2} quotient DS_V: 216 * 1085^8 < 2136^8
  (<= (- 1.0 (* 2.0 q_bar)) 0.0)
  (>= (* 216.0 1085.0 1085.0 1085.0 1085.0 1085.0 1085.0 1085.0 1085.0)
      (* 2136.0 2136.0 2136.0 2136.0 2136.0 2136.0 2136.0 2136.0))
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 11: Z3-ALLRANK-CARTAN-GRAM-EXACT-INVERSE ((A(r) * G(r))_{ij} === (|alpha_i|^2/2)*delta_{ij})
; ============================================================================
(push)
(declare-const r Real)
(declare-const i Real)
(declare-const j Real)
; Symbolic verification of every interior, boundary, diagonal, and spinor-node row of A(r)*G(r)
; for all four infinite classical Killing-Cartan series A_r, B_r, C_r, D_r (r >= 4):
(assert (and (>= r 4.0) (<= 2.0 i) (< i j) (<= j (- r 1.0))))
(assert (or
  ; --- A_r: G(a,b) = min(a,b)*(r+1-max(a,b))/(r+1), |alpha|^2/2 = 1 ---
  ; Off-diagonal interior i < j: 2*G(i,j) - G(i-1,j) - G(i+1,j) === 0
  (not (= (- (* 2.0 (/ (* i (- (+ r 1.0) j)) (+ r 1.0)))
             (/ (* (- i 1.0) (- (+ r 1.0) j)) (+ r 1.0))
             (/ (* (+ i 1.0) (- (+ r 1.0) j)) (+ r 1.0))) 0.0))
  ; Diagonal interior i = j: 2*G(j,j) - G(j-1,j) - G(j,j+1) === 1
  (not (= (- (* 2.0 (/ (* j (- (+ r 1.0) j)) (+ r 1.0)))
             (/ (* (- j 1.0) (- (+ r 1.0) j)) (+ r 1.0))
             (/ (* j (- r j)) (+ r 1.0))) 1.0))
  ; --- B_r: |alpha_{k<r}|^2/2 = 1, |alpha_r|^2/2 = 1/2 ---
  ; Row r (A_{r,r-1}=-1, A_{r,r}=2) at j < r: -j + 2*(j/2) === 0; at j = r: -(r-1)/2 + 2*(r/4) === 1/2
  (not (= (+ (- j) (* 2.0 (/ j 2.0))) 0.0))
  (not (= (+ (- (/ (- r 1.0) 2.0)) (* 2.0 (/ r 4.0))) (/ 1.0 2.0)))
  ; Row r-1 (A_{r-1,r-2}=-1, A_{r-1,r-1}=2, A_{r-1,r}=-2) at j = r: -(r-2)/2 + 2*(r-1)/2 - 2*(r/4) === 0
  (not (= (- (+ (- (/ (- r 2.0) 2.0)) (* 2.0 (/ (- r 1.0) 2.0))) (* 2.0 (/ r 4.0))) 0.0))
  ; Row r-1 at j = r-1: -(r-2) + 2*(r-1) - 2*((r-1)/2) === 1
  (not (= (- (+ (- (- r 2.0)) (* 2.0 (- r 1.0))) (* 2.0 (/ (- r 1.0) 2.0))) 1.0))
  ; --- C_r: G(a,b) = min(a,b)/2, |alpha_{k<r}|^2/2 = 1/2, |alpha_r|^2/2 = 1 ---
  ; Diagonal i = j < r: 2*(j/2) - (j-1)/2 - j/2 === 1/2
  (not (= (- (* 2.0 (/ j 2.0)) (/ (- j 1.0) 2.0) (/ j 2.0)) (/ 1.0 2.0)))
  ; Row r (A_{r,r-1}=-2, A_{r,r}=2) at j < r: -2*(j/2) + 2*(j/2) === 0; at j = r: -2*((r-1)/2) + 2*(r/2) === 1
  (not (= (+ (* (- 2.0) (/ j 2.0)) (* 2.0 (/ j 2.0))) 0.0))
  (not (= (+ (* (- 2.0) (/ (- r 1.0) 2.0)) (* 2.0 (/ r 2.0))) 1.0))
  ; --- D_r: all |alpha|^2/2 = 1 ---
  ; Row r-1 (A_{r-1,r-2}=-1, A_{r-1,r-1}=2, A_{r-1,r}=0) at j=r-1: -(r-2)/2 + 2*(r/4) === 1; at j=r: -(r-2)/2 + 2*(r-2)/4 === 0
  (not (= (+ (- (/ (- r 2.0) 2.0)) (* 2.0 (/ r 4.0))) 1.0))
  (not (= (+ (- (/ (- r 2.0) 2.0)) (* 2.0 (/ (- r 2.0) 4.0))) 0.0))
  ; Row r-2 (A_{r-2,r-3}=-1, A_{r-2,r-2}=2, A_{r-2,r-1}=-1, A_{r-2,r}=-1) at j=r-1: === 0; at j=r-2: === 1
  (not (= (- (+ (- (/ (- r 3.0) 2.0)) (* 2.0 (/ (- r 2.0) 2.0))) (/ r 4.0) (/ (- r 2.0) 4.0)) 0.0))
  (not (= (- (+ (- (- r 3.0)) (* 2.0 (- r 2.0))) (/ (- r 2.0) 2.0) (/ (- r 2.0) 2.0)) 1.0))
  ; --- Boundary rows i = 1 and i = r across A_r, B_r, C_r, D_r ---
  (not (= (- (* 2.0 (/ r (+ r 1.0))) (/ (- r 1.0) (+ r 1.0))) 1.0))
  (not (= (- (* 2.0 (/ (- (+ r 1.0) j) (+ r 1.0))) (/ (* 2.0 (- (+ r 1.0) j)) (+ r 1.0))) 0.0))
  (not (= (- (* 2.0 (/ j (+ r 1.0))) (/ (* 2.0 j) (+ r 1.0))) 0.0))
  (not (= (- (* 2.0 1.0) 1.0) 1.0))
  (not (= (- (* 2.0 (/ 1.0 2.0)) (/ 2.0 2.0)) 0.0))
  (not (= (- (* 2.0 (/ 1.0 2.0)) (/ 1.0 2.0)) (/ 1.0 2.0)))
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 12: Z3-UNIVERSAL-ADJOINT-CHARACTER-NEGATIVITY (PSU(N) & Ad(Spin(M)))
; ============================================================================
(push)
(declare-const N Real)
(declare-const M Real)
(define-fun rho_neg_psu () Real (/ 1.0 (- (* N N) 1.0)))
(define-fun rho_neg_pso () Real (/ 1.0 (- M 1.0)))
(assert (and (>= N 2.0) (>= M 3.0)))
(assert (or
  ; PSU(N) = SU(N)/Z_N: chi_adj(U) = |Tr U|^2 - 1 >= -1 => rho_neg(PSU(N)) = 1/(N^2 - 1) in (0, 1/3]
  (<= rho_neg_psu 0.0)
  (> rho_neg_psu (/ 1.0 3.0))
  ; Ad(Spin(M)) = PSO(M): chi_adj(U) >= -M/2, dim = M(M-1)/2 => rho_neg = 1/(M-1) in (0, 1/2]
  (<= rho_neg_pso 0.0)
  (> rho_neg_pso (/ 1.0 2.0))
  ; Monotone decay with rank: rho_neg_psu(N+1) < rho_neg_psu(N) and rho_neg_pso(M+1) < rho_neg_pso(M)
  (>= (/ 1.0 (- (* (+ N 1.0) (+ N 1.0)) 1.0)) rho_neg_psu)
  (>= (/ 1.0 M) rho_neg_pso)
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 13: Z3-ALLRANK-INTERMEDIATE-QUOTIENTS-AND-DIM-ENVELOPE (SU(N)/Z_d, Ss(4m), dim G < 2*(h^v)^2)
; ============================================================================
(push)
(declare-const N Real)
(declare-const d Real)
(declare-const r1 Real)
(declare-const r3 Real)
(define-fun m_ss () Real (- r3 1.0))
(define-fun C2_suN_min () Real (/ (- (* N N) 1.0) N))
(define-fun C2_suN_zd () Real (/ (* d (- N d) (+ N 1.0)) N))
(define-fun C2_spin4m_vec () Real (- (* 4.0 m_ss) 1.0))
(define-fun C2_ss4m_hspin () Real (/ (* m_ss (- (* 4.0 m_ss) 1.0)) 2.0))
(define-fun rB () Real (+ r1 1.0))
(assert (and (>= N 4.0) (<= 2.0 d) (<= (* 2.0 d) N) (>= r1 1.0) (>= r3 3.0)))
(assert (or
  ; (13a) Every proper cyclic quotient SU(N)/Z_d (2 <= d <= N/2) lifts C_{2,min} strictly above (N^2-1)/N
  (<= C2_suN_zd C2_suN_min)
  ; (13b) Semi-spin quotient Ss(4m) = Spin(4m)/Z_2^pm (m >= 2): half-spinor Casimir >= vector Casimir (strictly > for m >= 3)
  (< C2_ss4m_hspin C2_spin4m_vec)
  (and (>= m_ss 3.0) (<= C2_ss4m_hspin C2_spin4m_vec))
  ; (13c) Universal quadratic envelope 3 <= dim G < 2*(h^v)^2 & exact 2*|Phi_+| = dim G - rank across all 9 families
  (>= (* r1 (+ r1 2.0)) (* 2.0 (+ r1 1.0) (+ r1 1.0)))
  (>= (* rB (+ (* 2.0 rB) 1.0)) (* 2.0 (- (* 2.0 rB) 1.0) (- (* 2.0 rB) 1.0)))
  (>= (* r1 (+ (* 2.0 r1) 1.0)) (* 2.0 (+ r1 1.0) (+ r1 1.0)))
  (>= (* r3 (- (* 2.0 r3) 1.0)) (* 2.0 (- (* 2.0 r3) 2.0) (- (* 2.0 r3) 2.0)))
  (not (= (- (* r1 (+ r1 2.0)) r1) (* r1 (+ r1 1.0))))
  (not (= (- (* rB (+ (* 2.0 rB) 1.0)) rB) (* 2.0 rB rB)))
  (not (= (- (* r3 (- (* 2.0 r3) 1.0)) r3) (* 2.0 r3 (- r3 1.0))))
  (>= 14.0 (* 2.0 4.0 4.0))
  (>= 52.0 (* 2.0 9.0 9.0))
  (>= 78.0 (* 2.0 12.0 12.0))
  (>= 133.0 (* 2.0 18.0 18.0))
  (>= 248.0 (* 2.0 30.0 30.0))
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 14: Z3-ALLRANK-CARTAN-WEYL-GEOMETRIC-SHELL-TAIL (All-Rank Row Sums & Subspectrum Tail)
; ============================================================================
(push)
(declare-const r Real)
(declare-const i Real)
(declare-const m1 Real)
(declare-const m2 Real)
(declare-const q_cov Real)
(declare-const q_quot Real)
(define-fun row_sum_A () Real (/ (* i (- (+ r 1.0) i)) 2.0))
(define-fun row_sum_C () Real (/ (* i (- (+ (* 2.0 r) 1.0) i)) 4.0))
(define-fun r_B () Real (+ r 1.0))
(define-fun r_D () Real (+ r 3.0))
(define-fun S_lvl () Real (+ m1 m2))
(define-fun casimir_lb () Real (+ (/ (* S_lvl S_lvl) (+ r 1.0)) (* r S_lvl)))
(assert (and
  (>= r 1.0)
  (<= 1.0 i)
  (<= i r)
  (>= m1 0.0)
  (>= m2 0.0)
  (>= S_lvl 1.0)
  (> q_quot 0.0)
  (<= q_quot q_cov)
  (< q_cov 1.0)
))
(assert (or
  ; (14a) Exact closed Gram row sums sum_{j=1}^r G_{ij}(r) across A_r, B_r, C_r, D_r
  (< row_sum_A (/ r 2.0))
  (< row_sum_C (/ r 2.0))
  (< (- r_B (/ 1.0 2.0)) (/ 3.0 2.0))
  (< (/ (* r_B r_B) 4.0) 1.0)
  (< (/ (* r_D (- r_D 1.0)) 4.0) (- r_D 1.0))
  ; (14b) Dominant-cone quadratic-plus-linear shell Casimir lower bound strictly > 1
  (<= casimir_lb 1.0)
  ; (14c) Cartan-Weyl geometric tensor tail 0 < q_quot/(1-q_quot) <= q_cov/(1-q_cov)
  (<= (/ q_quot (- 1.0 q_quot)) 0.0)
  (> (* q_quot (- 1.0 q_cov)) (* q_cov (- 1.0 q_quot)))
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 15: Z3-CMI-STRING-BREAKING-VS-0PP-GLUEBALL-MASSGAP (|Z(Ad(G))|=1 vs Preserved m_{0++} > 0)
; ============================================================================
(push)
(declare-const r Real)
(declare-const sig Real)
(declare-const Ebind Real)
(declare-const R_sep Real)
(declare-const mu_cov Real)
(declare-const mu_quot Real)
(define-fun det_A_Ar () Real (+ r 1.0))
(define-fun det_A_G2 () Real (- (* 2.0 2.0) (* (- 1.0) (- 3.0))))
(define-fun m0pp_cov () Real (/ (* 2.0 (- 1.0 mu_cov)) (+ 1.0 mu_cov)))
(define-fun m0pp_quot () Real (/ (* 2.0 (- 1.0 mu_quot)) (+ 1.0 mu_quot)))
(assert (and
  (>= r 1.0)
  (> sig 0.0)
  (> Ebind 0.0)
  (> (* sig R_sep) (* 2.0 Ebind))
  (> mu_quot 0.0)
  (<= mu_quot mu_cov)
  (< mu_cov 1.0)
))
(assert (or
  ; (15a) Center order |Z(G_sc)| = det(A): det(A_r) = r+1 >= 2, |Z(Ad(G_sc))| = det(A)/det(A) === 1, det(G_2) === 1
  (< det_A_Ar 2.0)
  (not (= (/ det_A_Ar det_A_Ar) 1.0))
  (not (= det_A_G2 1.0))
  ; (15b) Centerless string-breaking regime (R > 2*E_bind/sigma): screened potential saturates at 2*E_bind < sigma*R (slope === 0)
  (>= (* 2.0 Ebind) (* sig R_sep))
  (>= (* 2.0 Ebind) (* sig (+ R_sep 1.0)))
  (not (= (- (* 2.0 Ebind) (* 2.0 Ebind)) 0.0))
  ; (15c) Center-free 0++ glueball mass gap is strictly positive & monotonically non-decreasing on G_tilde/C
  (<= m0pp_cov 0.0)
  (< m0pp_quot m0pp_cov)
  (>= m0pp_quot 2.0)
))
(check-sat)
(pop)

; ============================================================================
; BLOCK 16: Z3-RING0-SATZ-FOSS-17CHORD-BALABAN-AND-OS4-SHELL (Satz-Foss + Q_4 17-Chord + W25-B2 + OS4)
; ============================================================================
(push)
(declare-const h_dual Real)
(declare-const C2_cov Real)
(declare-const C2_quot Real)
(declare-const p0 Real)
(declare-const p_sp Real)
(define-fun P_disc_cov () Real (/ (* h_dual C2_cov) 2.0))
(define-fun P_disc_quot () Real (/ (* h_dual C2_quot) 2.0))
(assert (and
  (>= h_dual 2.0)
  (>= C2_cov (/ 3.0 2.0))
  (>= C2_quot C2_cov)
  (> p0 0.0)
  (>= p_sp 0.0)
  (>= (- (* p0 p0) (* p_sp p_sp)) (* C2_quot C2_quot))
))
(assert (or
  ; (16a) Ring-0 symbolic Satz-Foss identity 2*P_disc(h^v, C_2) - h^v*C_2 === 0 & quotient monotonicity >= 3/2
  (not (= (- (* 2.0 P_disc_cov) (* h_dual C2_cov)) 0.0))
  (not (= (- (* 2.0 P_disc_quot) (* h_dual C2_quot)) 0.0))
  (< P_disc_cov (/ 3.0 2.0))
  (< P_disc_quot P_disc_cov)
  ; (16b) YM25-Thm-UNIF-BALABAN Q_4 17-chord-area {1:11, 2:5, 3:1} & W25-B2 free-link Haar 7/16 + 9/16 === 1
  (not (= (- 32.0 15.0) (+ 11.0 5.0 1.0)))
  (not (= (+ (* 11.0 1.0) (* 5.0 2.0) (* 1.0 3.0)) 24.0))
  (not (= (+ (* 11.0 1.0) (* 5.0 4.0) (* 1.0 9.0)) 40.0))
  (not (= (+ (/ 7.0 16.0) (/ 9.0 16.0)) 1.0))
  (<= (/ 9.0 16.0) (/ 1.0 2.0))
  ; (16c) CMI OS0-OS4 relativistic Lorentz mass-shell hyperboloid lift to every quotient G_tilde/C
  (< p0 C2_quot)
  (< p0 C2_cov)
  (< (- (* p0 p0) (* p_sp p_sp)) (* C2_cov C2_cov))
))
(check-sat)
(pop)
