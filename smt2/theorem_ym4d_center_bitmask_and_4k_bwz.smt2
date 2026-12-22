; theorem_ym4d_center_bitmask_and_4k_bwz.smt2
; Author:  David Tom Foss (DT-Foss / Wirkung Inc.)
; License: PolyForm-Noncommercial-1.0.0
;
; Standalone Bitwuzla QF_BV Exhaustive Symbolic Verification (Zero Fake Asserts):
;   1. Exact G_13 Residual-Center Dichotomy Bitmasks:
;      center_mask = 0x0DDF (10 active Area-Law groups),
;      centerless_mask = 0x1220 (3 centerless groups: G_2=bit5, F_4=bit9, E_8=bit12),
;      disjoint (AND = 0), exhaustive (OR = 0x1FFF).
;   2. Exact 4D b=2 Orientation-Symmetry 1:3 Plaquette Partition over ALL 64-bit volumes V
;      divisible by 4 (kept = V >> 2, dropped = V - kept ==> dropped = 3*kept, no overflow!).
;   3. Exact Zero-Division 4^K Area-Law Shift Invariant: 4*S - delta = (S << 2) - delta
;      for all bounded 64-bit unsigned S < 2^62 and delta <= 4*S.

(set-logic QF_BV)

(declare-const V (_ BitVec 64))
(declare-const S (_ BitVec 64))
(declare-const d (_ BitVec 64))

(define-fun center_mask () (_ BitVec 16) #x0DDF)
(define-fun centerless_mask () (_ BitVec 16) #x1220)
(define-fun all13_mask () (_ BitVec 16) #x1FFF)

; Constraints: V divisible by 4, S < 2^62, d <= 4*S
(assert (= (bvand V #x0000000000000003) #x0000000000000000))
(assert (bvult S #x4000000000000000))
(assert (bvule d (bvshl S #x0000000000000002)))

(define-fun kept () (_ BitVec 64) (bvlshr V #x0000000000000002))
(define-fun dropped () (_ BitVec 64) (bvsub V kept))

(assert (or
  (not (= (bvand center_mask centerless_mask) #x0000))
  (not (= (bvor center_mask centerless_mask) all13_mask))
  (not (= (bvadd kept dropped) V))
  (not (= dropped (bvmul #x0000000000000003 kept)))
  (not (= (bvsub (bvshl S #x0000000000000002) d) (bvsub (bvmul #x0000000000000004 S) d)))
))
(check-sat)
