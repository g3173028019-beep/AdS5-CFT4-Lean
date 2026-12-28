import Mathlib

/-! Physical O(6) maximum-charge TBA scattering kernel in the real
Fourier representation of Basso–Korchemsky 0805.4194 Eq.(68).
This representation and its identification with the SYM strong FRS
reduction are physical inputs. We construct the actual L¹ transform
with absolute convergence, boundedness, continuity, and evenness. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Dilute
open Real Set MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def weight(t:ℝ):ℝ:=(exp t+1)/(exp (2*t)+1)
def kernel(u:ℝ):ℝ:=(2/Real.pi^2)*∫t in Ioi (0:ℝ),cos (2*u*t/Real.pi)*weight t
def cap:ℝ:=4/Real.pi^2

theorem weight_pos(t:ℝ):0<weight t:=by unfold weight;positivity
theorem weight_bound {t:ℝ}(T:0≤t):weight t≤2*exp (-t):=by
  have E:1≤exp t:=Real.one_le_exp T
  unfold weight
  rw [show exp (2*t)=(exp t)^2 by rw [two_mul,exp_add,pow_two],exp_neg]
  apply (div_le_iff₀ (by positivity:0<(exp t)^2+1)).2
  field_simp [show exp t≠0 by positivity]
  nlinarith [sq_nonneg (exp t-1)]

theorem integrand_bound(u t:ℝ)(T:0<t):
    ‖cos (2*u*t/Real.pi)*weight t‖≤2*exp (-t):=by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos t)]
  exact (mul_le_of_le_one_left (weight_pos t).le (abs_cos_le_one _)).trans (weight_bound T.le)

theorem actual_L1(u:ℝ):IntegrableOn (fun t=>cos (2*u*t/Real.pi)*weight t) (Ioi 0):=by
  apply ((integrableOn_exp_neg_Ioi 0).const_mul 2).mono'
    (by unfold weight;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  exact integrand_bound u t T

theorem actual_cap(u:ℝ):|kernel u|≤cap:=by
  unfold kernel cap
  rw [abs_mul,abs_of_nonneg (by positivity:0≤2/Real.pi^2)]
  have E:‖∫t in Ioi (0:ℝ),cos (2*u*t/Real.pi)*weight t‖≤
      ∫t in Ioi (0:ℝ),2*exp (-t):=by
    apply norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul 2)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact integrand_bound u t T
  rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one,Real.norm_eq_abs] at E
  have P:0≤2/Real.pi^2:=by positivity
  calc _≤(2/Real.pi^2)*2:=mul_le_mul_of_nonneg_left E P
       _=_:=by ring

theorem kernel_cont:Continuous kernel:=by
  unfold kernel
  apply continuous_const.mul
  apply MeasureTheory.continuous_of_dominated (bound:=fun t:ℝ=>2*exp (-t))
  · exact fun u=>(actual_L1 u).aestronglyMeasurable
  · intro u
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact integrand_bound u t T
  · exact (integrableOn_exp_neg_Ioi 0).const_mul _
  · apply ae_of_all
    intro t
    exact ((Real.continuous_cos.comp (by fun_prop:Continuous (fun u:ℝ=>2*u*t/Real.pi))).mul continuous_const)

theorem kernel_even(u:ℝ):kernel (-u)=kernel u:=by
  unfold kernel
  have E:(fun t:ℝ=>cos (2*(-u)*t/Real.pi)*weight t)=(fun t=>cos (2*u*t/Real.pi)*weight t):=by
    funext t
    rw [show 2*(-u)*t/Real.pi=-(2*u*t/Real.pi) by ring,cos_neg]
  rw [E]

#print axioms actual_L1
#print axioms kernel_cont
#print axioms actual_cap
end AdS5CFT4.Perturbative.O6Dilute
