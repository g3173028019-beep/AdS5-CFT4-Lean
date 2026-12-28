import AdS5CFT4.Moduli.CoulombTenRootWave
/-! Lorentz dot and exterior contraction of the actual
bookkeeping covectors in the reduced ten-label action. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombLongitudinal
open Gauge ScalarPhoton Finset
open scoped BigOperators

theorem dot10_symm(u v:Cov10):dot10 u v=dot10 v u:=by
  unfold dot10
  apply sum_congr rfl
  intro i _
  ring

theorem dot10_add_left(u v w:Cov10):dot10 (u+v) w=dot10 u w+dot10 v w:=by
  unfold dot10
  simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib]

theorem dot10_sub_left(u v w:Cov10):dot10 (u-v) w=dot10 u w-dot10 v w:=by
  unfold dot10
  simp only [Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]

theorem dot10_neg_left(u v:Cov10):dot10 (-u) v= -dot10 u v:=by
  unfold dot10
  simp [Pi.neg_apply,mul_neg,neg_mul,sum_neg_distrib]

theorem dot10_smul_left(c:ℝ)(u v:Cov10):dot10 (c • u) v=c*dot10 u v:=by
  unfold dot10
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem dot10_add_right(u v w:Cov10):dot10 u (v+w)=dot10 u v+dot10 u w:=by
  rw [dot10_symm u _,dot10_add_left,dot10_symm v u,dot10_symm w u]
theorem dot10_sub_right(u v w:Cov10):dot10 u (v-w)=dot10 u v-dot10 u w:=by
  rw [dot10_symm u _,dot10_sub_left,dot10_symm v u,dot10_symm w u]
theorem dot10_neg_right(u v:Cov10):dot10 u (-v)= -dot10 u v:=by rw [dot10_symm u _,dot10_neg_left,dot10_symm v u]
theorem dot10_smul_right(c:ℝ)(u v:Cov10):dot10 u (c • v)=c*dot10 u v:=by
  rw [dot10_symm u _,dot10_smul_left,dot10_symm v u]
theorem dot10_zero(u:Cov10):dot10 u 0=0:=by simp [dot10]

theorem momentum_color_sum {N:ℕ}(x:Positions N)(a b c:Fin N)(p q r:V4)(hp:p+q+r=0):
    fullMomentum x a b p+fullMomentum x b c q+fullMomentum x c a r=0:=by
  ext i
  cases i with
  | inl μ =>
    have H:=congrFun hp μ
    simp only [Pi.add_apply,Pi.zero_apply] at H
    simp [fullMomentum,lower]
    linear_combination eta μ*H
  | inr I => simp only [fullMomentum,Pi.add_apply,Pi.zero_apply,Sum.elim_inr,displacement];ring

theorem true_root_norm {N:ℕ}(x:Positions N)(a b:Fin N)(p:V4):
    dot10 (fullMomentum x a b p) (fullMomentum x a b p)=
      mdot p p+∑I:ScalarLabel,(displacement x a b I)^2:=by
  unfold dot10
  rw [Fintype.sum_sum_type]
  congr 1
  · unfold mdot
    apply sum_congr rfl
    intro μ _
    simp [fullMomentum,weight10,lower,eta]
    split_ifs <;>ring
  · simp [fullMomentum,weight10,pow_two]

def wedgePair10(P u v w:Cov10):ℝ:=∑i,∑j,weight10 i*weight10 j*wedge10 P u i j*wedge10 v w i j

theorem factor_two_sum(A B:Label→ℝ):
    (∑i:Label,∑j:Label,A i*B j)=(∑i,A i)*(∑j,B j):=by
  simp_rw [←mul_sum]
  rw [sum_mul]

theorem actual_wedgePair(P u v w:Cov10):
    wedgePair10 P u v w=2*(dot10 P v*dot10 u w-dot10 P w*dot10 u v):=by
  unfold wedgePair10
  let d (a b:Cov10)(i:Label):ℝ:=weight10 i*a i*b i
  have H(i j:Label):weight10 i*weight10 j*wedge10 P u i j*wedge10 v w i j=
      d P v i*d u w j-d P w i*d u v j-d u v i*d P w j+d u w i*d P v j:=by
    unfold wedge10 d
    ring
  simp only [H,sum_sub_distrib,sum_add_distrib,factor_two_sum]
  unfold d dot10
  ring

#print axioms true_root_norm
#print axioms momentum_color_sum
#print axioms actual_wedgePair
end AdS5CFT4.Moduli.CoulombLongitudinal
