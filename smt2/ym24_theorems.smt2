; YM24 Standalone SMT-LIB 2.6 Proof Bundle — Author: David Tom Foss (DT-Foss)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun w_s () Real)
(declare-fun l_s () Real)
(declare-fun u_s () Real)
(assert
 (> w_s 0.0))
(assert
 (>= l_s 0.0))
(assert
 (<= l_s 1.0))
(assert
 (> u_s 0.0))
(assert
 (< u_s 1.0))
(assert
 (let ((?x1220 (^ (+ (+ 1.0 (* 5.0 w_s)) (* (* (/ 25.0 2.0) w_s) w_s)) 4.0)))
(or (>= (^ (+ 1.0 (* 5.0 w_s)) 4.0) ?x1220) (>= (^ u_s 2.0) u_s) (and (distinct (+ (- 1.0 l_s) l_s) 1.0) true))))
(check-sat)

