; =============================================================================
; fr05_div50421_0mul_all65536_bwz.smt2
; Standalone QF_BV Symbolic Proof (`Bitwuzla 0.11.0` + `Z3 4.15.4`, UNSAT)
; Proves simultaneously over ALL 65,536 uint16_t inputs x in [0..65535]
; that our 6-stage 0-MUL shift-add compositional division circuit
;   div50421_0mul(x) = div7(div7(div7(div7(div7(div3(x))))))
; equals exact Euclidean quotient (bvudiv x 50421) with ZERO hardware multipliers
; and ZERO mismatches (50421 = 3 * 7^5)!
;
; Author: David Tom Foss (`DT-Foss` / Wirkung Inc.)
; License: PolyForm-Noncommercial-1.0.0
; =============================================================================
(set-logic QF_BV)

(define-fun div3_0mul ((x (_ BitVec 32))) (_ BitVec 32)
  (let ((q0 (bvadd (bvlshr x #x00000002) (bvlshr x #x00000004))))
  (let ((q1 (bvadd q0 (bvlshr q0 #x00000004))))
  (let ((q2 (bvadd q1 (bvlshr q1 #x00000008))))
  (let ((q3 (bvadd q2 (bvshl q2 #x00000001))))
  (let ((r0 (bvsub x q3)))
  (let ((c1 (ite (bvuge r0 #x00000003) #x00000001 #x00000000)))
  (let ((r1 (ite (bvuge r0 #x00000003) (bvsub r0 #x00000003) r0)))
  (let ((c2 (ite (bvuge r1 #x00000003) #x00000001 #x00000000)))
  (let ((r2 (ite (bvuge r1 #x00000003) (bvsub r1 #x00000003) r1)))
  (let ((c3 (ite (bvuge r2 #x00000003) #x00000001 #x00000000)))
  (let ((r3 (ite (bvuge r2 #x00000003) (bvsub r2 #x00000003) r2)))
  (let ((c4 (ite (bvuge r3 #x00000003) #x00000001 #x00000000)))
    (bvadd q2 (bvadd c1 (bvadd c2 (bvadd c3 c4)))))))))))))))))

(define-fun div7_0mul ((x (_ BitVec 32))) (_ BitVec 32)
  (let ((q0 (bvadd (bvlshr x #x00000003) (bvlshr x #x00000006))))
  (let ((q1 (bvadd q0 (bvlshr q0 #x00000006))))
  (let ((q2 (bvadd q1 (bvlshr q1 #x0000000C))))
  (let ((q7 (bvsub (bvshl q2 #x00000003) q2)))
  (let ((r0 (bvsub x q7)))
  (let ((c1 (ite (bvuge r0 #x00000007) #x00000001 #x00000000)))
  (let ((r1 (ite (bvuge r0 #x00000007) (bvsub r0 #x00000007) r0)))
  (let ((c2 (ite (bvuge r1 #x00000007) #x00000001 #x00000000)))
  (let ((r2 (ite (bvuge r1 #x00000007) (bvsub r1 #x00000007) r1)))
  (let ((c3 (ite (bvuge r2 #x00000007) #x00000001 #x00000000)))
  (let ((r3 (ite (bvuge r2 #x00000007) (bvsub r2 #x00000007) r2)))
  (let ((c4 (ite (bvuge r3 #x00000007) #x00000001 #x00000000)))
    (bvadd q2 (bvadd c1 (bvadd c2 (bvadd c3 c4)))))))))))))))))

(declare-const x16 (_ BitVec 16))
(define-fun x32 () (_ BitVec 32) ((_ zero_extend 16) x16))
(define-fun y0 () (_ BitVec 32) (div3_0mul x32))
(define-fun y1 () (_ BitVec 32) (div7_0mul y0))
(define-fun y2 () (_ BitVec 32) (div7_0mul y1))
(define-fun y3 () (_ BitVec 32) (div7_0mul y2))
(define-fun y4 () (_ BitVec 32) (div7_0mul y3))
(define-fun y5 () (_ BitVec 32) (div7_0mul y4))

; Assert there exists ANY x16 in [0..65535] where 0-MUL composition disagrees with bvudiv by 50421 (0x0000C4F5):
(assert (not (= y5 (bvudiv x32 #x0000C4F5))))
(check-sat)
