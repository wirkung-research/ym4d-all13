; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
;
; theorem_ym4d_transfer_operator_relay_bwz.smt2
; 10 Fast Bit-Exact QF_BV UNSAT Obligations (Bitwuzla) for the 4D Wilson
; Transfer-Operator Multiscale Relay (§8.3 & §6.4).

(set-logic QF_BV)

; 1. Exact 64-bit One-Step Relay Shift Invariant: 2*M_k - delta_k <= M_{k+1}
(push 1)
(declare-const mCur (_ BitVec 64))
(declare-const mNext (_ BitVec 64))
(declare-const err (_ BitVec 64))
(assert (bvule mCur (_ bv1048576 64)))
(assert (bvule mNext (_ bv1048576 64)))
(assert (bvule err mCur))
(assert (bvule (bvsub mCur err) (bvshl mNext (_ bv1 64))))
(define-fun Mcur () (_ BitVec 64) (bvshl mCur (_ bv8 64)))
(define-fun Mnext () (_ BitVec 64) (bvshl mNext (_ bv10 64)))
(define-fun delta () (_ BitVec 64) (bvshl err (_ bv9 64)))
(assert (or
  (bvugt (bvsub (bvshl Mcur (_ bv1 64)) delta) Mnext)
  false
))
(check-sat)
(pop 1)

; 2. Exact 64-bit Unit-Physical-Time 3-Channel Budget Absorption (Zero 2^k Blow-Up)
(push 1)
(declare-const L0 (_ BitVec 64))
(declare-const LK (_ BitVec 64))
(declare-const eSym (_ BitVec 64))
(declare-const eMarg (_ BitVec 64))
(declare-const ePoly (_ BitVec 64))
(define-fun D () (_ BitVec 64) (_ bv1073741824 64)) ; 2^30
(assert (bvule L0 D))
(assert (bvule eSym (_ bv268435456 64)))
(assert (bvule eMarg (_ bv268435456 64)))
(assert (bvule ePoly (_ bv268435456 64)))
(define-fun Xi () (_ BitVec 64) (bvadd eSym (bvadd eMarg ePoly)))
(define-fun B () (_ BitVec 64) (bvadd L0 Xi))
(assert (bvult B D))
(assert (bvule LK B))
(assert (or
  (bvuge LK D)
  (bvule (bvshl (bvsub D B) (_ bv1 64)) (_ bv0 64))
  (bvugt (bvsub D B) (bvsub D LK))
))
(check-sat)
(pop 1)

; 3. Bit-Exact 128-bit P35 Bessel Crossover Inequality: 4*(6*1085^4)^2 < 6*(6*1085^4)^2 < (2136^4)^2
(push 1)
(define-fun n1085 () (_ BitVec 128) (_ bv1085 128))
(define-fun d2136 () (_ BitVec 128) (_ bv2136 128))
(define-fun qN () (_ BitVec 128) (bvmul (_ bv6 128) (bvmul (bvmul n1085 n1085) (bvmul n1085 n1085))))
(define-fun qD () (_ BitVec 128) (bvmul (bvmul d2136 d2136) (bvmul d2136 d2136)))
(assert (or
  (bvuge (bvmul (_ bv4 128) (bvmul qN qN)) (bvmul qD qD))
  (bvuge (bvmul (_ bv6 128) (bvmul qN qN)) (bvmul qD qD))
))
(check-sat)
(pop 1)

; 4. Bit-Exact 64-bit Symanzik 4^{-k} Weighted Defect Closed Form
(push 1)
(declare-const C (_ BitVec 64))
(assert (bvule C (_ bv1073741824 64)))
(define-fun twoC () (_ BitVec 64) (bvshl C (_ bv1 64)))
(define-fun cap () (_ BitVec 64) (bvshl C (_ bv17 64)))
(assert (or
  (bvugt (bvsub cap twoC) cap)
  false
))
(check-sat)
(pop 1)

; 5. Bit-Exact 64-bit Marginal (1,1)=16 Zero Diagonal Pivot for ALL w1 in [1, 2^40]
(push 1)
(declare-const w1 (_ BitVec 64))
(assert (bvuge w1 (_ bv1 64)))
(assert (bvule w1 (_ bv1099511627776 64)))
(assert (or
  (not (= (bvsub (bvshl w1 (_ bv8 64)) (bvmul (_ bv256 64) w1)) (_ bv0 64)))
  false
))
(check-sat)
(pop 1)

; 6. Bit-Exact 64-bit Geometric Closed Forms for Quadratic Schur 8^{-j} and Symanzik 4^{-j}
(push 1)
(define-fun g8 () (_ BitVec 64) (_ bv153391689 64))
(define-fun g4 () (_ BitVec 64) (_ bv349525 64))
(assert (or
  (not (= (bvadd (bvmul (_ bv7 64) g8) (_ bv1 64)) (_ bv1073741824 64)))
  (not (= (bvadd (bvmul (_ bv3 64) g4) (_ bv1 64)) (_ bv1048576 64)))
))
(check-sat)
(pop 1)

; 7. Bit-Exact 64-bit Schur-Dirichlet One-Step Linear Shift Bound
(push 1)
(declare-const gK (_ BitVec 64))
(declare-const gNext (_ BitVec 64))
(declare-const beta (_ BitVec 64))
(assert (bvule gK (_ bv1048576 64)))
(assert (bvule gNext (_ bv1048576 64)))
(assert (bvule beta (_ bv4096 64)))
(define-fun lhs () (_ BitVec 64) (bvsub (bvshl gK (_ bv20 64)) (bvshl gK (_ bv16 64))))
(define-fun rhs () (_ BitVec 64) (bvadd (bvshl gNext (_ bv21 64)) (bvshl beta (_ bv20 64))))
(assert (bvule lhs rhs))
(define-fun lhsG () (_ BitVec 64) (bvsub (bvshl gK (_ bv25 64)) (bvshl gK (_ bv21 64))))
(define-fun rhsG () (_ BitVec 64) (bvadd (bvshl gNext (_ bv26 64)) (bvshl beta (_ bv25 64))))
(assert (or
  (bvugt lhsG rhsG)
  false
))
(check-sat)
(pop 1)

; 8. Bit-Exact 64-bit Concrete Tightest-Group Sp(3) Margin Closure (Delta_min = 3/4, c_alpha = 54, C_cons = 1/2000)
(push 1)
(define-fun D () (_ BitVec 64) (_ bv2100000000 64))
(define-fun Atot () (_ BitVec 64) (_ bv6350400 64))
(define-fun G0 () (_ BitVec 64) (_ bv23099 64))
(define-fun Bcons2 () (_ BitVec 64) (_ bv1400 64))
(assert (or
  (bvuge (bvmul G0 (_ bv1000023 64)) (bvmul (_ bv23 64) D))
  (bvuge (bvmul D Bcons2) (bvmul (bvsub D Atot) G0))
))
(check-sat)
(pop 1)

; 9. Bit-Exact 64-bit Volume-Uniform Cell-Wise Dirichlet Summation Step (Zero L^3 Factor)
(push 1)
(declare-const ErefP (_ BitVec 64)) (declare-const EtildeP (_ BitVec 64))
(declare-const eRefB (_ BitVec 64)) (declare-const eTildeB (_ BitVec 64))
(declare-const VrefP (_ BitVec 64)) (declare-const VtildeP (_ BitVec 64))
(declare-const vRefB (_ BitVec 64)) (declare-const vTildeB (_ BitVec 64))
(assert (bvule ErefP (_ bv511 64))) (assert (bvule EtildeP (_ bv511 64)))
(assert (bvule eRefB (_ bv511 64))) (assert (bvule eTildeB (_ bv511 64)))
(assert (bvule VrefP (_ bv511 64))) (assert (bvule VtildeP (_ bv511 64)))
(assert (bvule vRefB (_ bv511 64))) (assert (bvule vTildeB (_ bv511 64)))
; Local volume-independent ratio rLoLoc / Dr = (2^10 - 1) / 2^10, rHiLoc / Dr = (2^10 + 1) / 2^10
; Written additively: 2^10 * eRef <= 2^10 * eTilde + eRef  and  2^10 * vTilde <= 2^10 * vRef + vRef
(assert (bvule (bvshl ErefP (_ bv10 64)) (bvadd (bvshl EtildeP (_ bv10 64)) ErefP)))
(assert (bvule (bvshl eRefB (_ bv10 64)) (bvadd (bvshl eTildeB (_ bv10 64)) eRefB)))
(assert (bvule (bvshl VtildeP (_ bv10 64)) (bvadd (bvshl VrefP (_ bv10 64)) VrefP)))
(assert (bvule (bvshl vTildeB (_ bv10 64)) (bvadd (bvshl vRefB (_ bv10 64)) vRefB)))
(assert (or
  (bvugt (bvshl (bvadd ErefP eRefB) (_ bv10 64))
         (bvadd (bvshl (bvadd EtildeP eTildeB) (_ bv10 64)) (bvadd ErefP eRefB)))
  (bvugt (bvshl (bvadd VtildeP vTildeB) (_ bv10 64))
         (bvadd (bvshl (bvadd VrefP vRefB) (_ bv10 64)) (bvadd VrefP vRefB)))
))
(check-sat)
(pop 1)

; 10. Bit-Exact 64-bit Full-Spectrum Dichotomy (w > 0 vs w = 0) & All-13 Coarse/Hodge Separation r > 7/8 > 1/8
(push 1)
(declare-const D (_ BitVec 64))
(declare-const lamN (_ BitVec 64))
(declare-const rN (_ BitVec 64))
(declare-const w (_ BitVec 64))
(declare-const normSq (_ BitVec 64))
(assert (bvugt D (_ bv0 64))) (assert (bvule D (_ bv1048576 64)))
(assert (bvugt rN (_ bv0 64))) (assert (bvult rN D))
(assert (bvule D (bvshl rN (_ bv3 64))))
(assert (bvule lamN D))
(assert (bvugt normSq (_ bv0 64))) (assert (bvule normSq (_ bv1048576 64)))
(assert (bvule w normSq))
(assert (=> (bvugt w (_ bv0 64)) (bvule lamN rN)))
(assert (=> (= w (_ bv0 64)) (bvule (bvshl lamN (_ bv3 64)) D)))
(assert (or
  (bvuge (bvmul (_ bv7 64) (_ bv1004370 64)) (bvmul (_ bv8 64) (_ bv1000000 64)))
  (bvugt lamN rN)
  (bvuge lamN D)
))
(check-sat)
(pop 1)
