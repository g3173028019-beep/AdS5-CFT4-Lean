import AdS5CFT4.Moduli.CoulombYukawaSphereMap
import AdS5CFT4.Moduli.CoulombYukawaPermutation
/-! Ordered actual Maurer product at a unit mass vector with
tangent directions. The five factors reduce to the known
six-gamma chirality trace without a 4×4^5 brute-force product. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding
open SUSY.Scalar Matrix
open scoped Matrix InnerProductSpace

theorem tangent_swap {n v:E6}(h:inner ℝ n v=0):
    massMap v*(massMap n)ᴴ= -(massMap n*(massMap v)ᴴ):=by
  have H:=mass_clifford n v
  simp [h] at H
  exact eq_neg_of_add_eq_zero_right H

theorem tangent_right_swap {n v:E6}(h:inner ℝ n v=0):
    (massMap n)ᴴ*massMap v= -((massMap v)ᴴ*massMap n):=by
  have H:=right_clifford n v
  simp [h] at H
  exact eq_neg_of_add_eq_zero_left H

theorem actual_pair {n:E6}(hn:‖n‖=1)(v w:E6)(ht:inner ℝ n w=0):
    rightMaurer n v*rightMaurer n w= -(massMap v*(massMap w)ᴴ):=by
  have U:massMap n*(massMap n)ᴴ=1:=Matrix.mem_unitaryGroup_iff.mp (mass_unitary hn)
  unfold rightMaurer
  calc
    _=massMap v*((massMap n)ᴴ*massMap w)*(massMap n)ᴴ:=by simp [mul_assoc]
    _= -(massMap v*(massMap w)ᴴ):=by
      rw [tangent_right_swap ht]
      simp only [mul_neg,neg_mul,mul_assoc,U,mul_one]

theorem right_anticommute {n v w:E6}(hn:‖n‖=1)
    (hv:inner ℝ n v=0)(hw:inner ℝ n w=0)(orth:inner ℝ v w=0):
    rightMaurer n v*rightMaurer n w= -(rightMaurer n w*rightMaurer n v):=by
  rw [actual_pair hn v w hw,actual_pair hn w v hv,neg_neg]
  have H:=mass_clifford v w
  simp [orth] at H
  exact (eq_neg_of_add_eq_zero_right H).symm

theorem cyclic_five_trace(Q:FourByFour)(P:Fin 5→FourByFour):
    (prodFive (fun i=>Q*P i)).trace=(prodFive (fun i=>P i*Q)).trace:=by
  let B:=P 0*Q*P 1*Q*P 2*Q*P 3*Q*P 4
  have H1:prodFive (fun i=>Q*P i)=Q*B:=by unfold prodFive B; simp only [mul_assoc]
  have H2:prodFive (fun i=>P i*Q)=B*Q:=by unfold prodFive B; simp only [mul_assoc]
  rw [H1,H2,Matrix.trace_mul_comm]

theorem actual_left_right_trace(n:E6)(v:Fin 5→E6):
    (prodFive (fun i=>leftMaurer n (v i))).trace=
      (prodFive (fun i=>rightMaurer n (v i))).trace:=
  cyclic_five_trace (massMap n)ᴴ (fun i=>massMap (v i))

theorem actual_ordered_right_trace {n:E6}(hn:‖n‖=1)(v:Fin 5→E6)
    (ht:∀i,inner ℝ n (v i)=0):
    (prodFive (fun i=>rightMaurer n (v i))).trace=
      -chiralTrace (coords n) (coords (v 0)) (coords (v 1))
        (coords (v 2)) (coords (v 3)) (coords (v 4)):=by
  unfold prodFive
  rw [show rightMaurer n (v 0)*rightMaurer n (v 1)*rightMaurer n (v 2)*
      rightMaurer n (v 3)*rightMaurer n (v 4)=
      rightMaurer n (v 0)*(rightMaurer n (v 1)*rightMaurer n (v 2))*
        (rightMaurer n (v 3)*rightMaurer n (v 4)) by simp [mul_assoc]]
  rw [actual_pair hn _ _ (ht 2),actual_pair hn _ _ (ht 4)]
  unfold rightMaurer
  rw [tangent_swap (ht 0)]
  simp only [neg_mul,mul_neg,neg_neg,Matrix.trace_neg]
  unfold chiralTrace block
  simp only [actual_map]

theorem actual_ordered_left_trace {n:E6}(hn:‖n‖=1)(v:Fin 5→E6)
    (ht:∀i,inner ℝ n (v i)=0):
    (prodFive (fun i=>leftMaurer n (v i))).trace=
      -chiralTrace (coords n) (coords (v 0)) (coords (v 1))
        (coords (v 2)) (coords (v 3)) (coords (v 4)):=by
  rw [actual_left_right_trace,actual_ordered_right_trace hn v ht]

#print axioms actual_pair
#print axioms right_anticommute
#print axioms actual_ordered_left_trace
end AdS5CFT4.Moduli.YukawaWinding
