import AdS5CFT4.SUSY.CrossRatioHeat
import AdS5CFT4.SUSY.IntegratedPermutations

/-! # Positive cross-ratio heat transform, including its normalization
The physical square-root Gram measure is supported only at U,V>0.
Its two-center Laplace transform is
2π exp(−AB/(A+B))/(A+B)², without an unknown surface-area factor. -/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.SUSY.CrossHeat
open IntegratedFrame

theorem disc_nonpos {u v:ℝ}(h:u≤0 ∨ v≤0):disc u v≤0:=by
  rcases h with a|a
  · rw [d_sym];unfold disc;nlinarith only [a,sq_nonneg (1+u-v)]
  · unfold disc;nlinarith only [a,sq_nonneg (1+v-u)]

theorem heat_constant {c:ℝ}(C:0<c):
    4*sqrt (π/c)*kMass c=2*π/c^2:=by
  have G:Gamma (3/2:ℝ)=sqrt π/2:=by
    rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num:(1/2:ℝ)≠0),Gamma_one_half_eq];ring
  have H:(1/c)^(3/2:ℝ) = (1/c)*sqrt (1/c):=by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,rpow_add (one_div_pos.mpr C),rpow_one,sqrt_eq_rpow]
  unfold kMass
  rw [G,H,sqrt_div pi_pos.le,sqrt_div zero_le_one,sqrt_one]
  field_simp [(sqrt_pos.mpr C).ne',C.ne'];nlinarith only [sq_sqrt C.le,sq_sqrt pi_pos.le]

theorem transform_heat {A B:ℝ}(C:0<A+B):
    (∫v,∫u,w A B u v ∂half ∂half)=2*π/(A+B)^2*exp (-(A*B/(A+B))) := by
  have H (v:ℝ): ∫u,w A B u v ∂half=∫u,w A B u v:=
    positive_support (fun u hu↦by simp [w,sqrt_eq_zero_of_nonpos (disc_nonpos (Or.inl hu))])
  simp_rw [H]
  rw [show (∫v,∫u,w A B u v ∂volume ∂half)=∫v,∫u,w A B u v by
    apply positive_support;intro v hv;simp [w,sqrt_eq_zero_of_nonpos (disc_nonpos (v:=v) (Or.inr hv))],heat C]
  unfold gMass;linear_combination exp (-(A*B/(A+B)))*(heat_constant C)

theorem int_exp {A:ℝ}(a:0<A):Integrable (fun u:ℝ↦exp (-(A*u))) half:=by
  apply Integrable.of_integral_ne_zero
  have H:=Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num:0<(1:ℝ)) a
  simp only [sub_self,rpow_zero,one_mul,rpow_one,Gamma_one,mul_one] at H
  exact H.trans_ne (one_div_pos.mpr a).ne'

theorem heat_joint {A B:ℝ}(a:0<A)(b:0<B):
    Integrable (fun z:ℝ×ℝ↦w A B z.2 z.1) (half.prod half):=by
  have H:0<kMass B:=by unfold kMass;exact mul_pos (rpow_pos_of_pos (one_div_pos.mpr b) _) (Gamma_pos_of_pos (by norm_num))
  have K:Integrable (k B) half:=(Integrable.of_integral_ne_zero ((k_mass b).trans_ne H.ne')).restrict
  apply ((K.mul_prod (int_exp a)).const_mul 2).mono' (by unfold w disc;fun_prop)
  filter_upwards with z
  have D:disc z.2 z.1≤4*z.1:=by unfold disc;linarith only [sq_nonneg (1+z.1-z.2)]
  have Q:sqrt (disc z.2 z.1)≤2*sqrt z.1:=by simpa only [sqrt_mul (by norm_num:0≤(4:ℝ)),show sqrt (4:ℝ)=2 by norm_num] using sqrt_le_sqrt D
  change ‖w A B z.2 z.1‖≤2*(k B z.1*exp (-(A*z.2)))
  unfold w k;rw [norm_eq_abs,abs_of_nonneg (by positivity),neg_add,exp_add]
  linear_combination (exp (-(A*z.2))*exp (-(B*z.1)))*Q

#print axioms transform_heat
#print axioms heat_joint
end AdS5CFT4.SUSY.CrossHeat
