import AdS5CFT4.Localization.SchurGasKernel
/-! # True high-temperature one-particle Schur trace
Keep rank fixed and write r=e^{−β}, q=r², as in Bourdier--Drukker--Felix.
The one-body spectrum consists of paired half-odd modes; its trace
is a midpoint sum of an integrable sech profile. This is the actual
positive Fourier gas, not an ensemble replacement. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
def hotProfile(x:ℝ):ℝ:=2*exp (-x)/(1+exp (-x)^2)
def hotPrimitive(x:ℝ):ℝ:=(-2)*arctan (exp (-x))
theorem hot_pos(x:ℝ):0<hotProfile x:=by unfold hotProfile;positivity
theorem hot_cosh(x:ℝ):hotProfile x=1/cosh x:=by
  unfold hotProfile
  rw [Real.cosh_eq,exp_neg]
  have E:exp x≠0:=(exp_pos x).ne'
  field_simp [E] <;>ring
theorem hot_anti:AntitoneOn hotProfile (Ici 0):=by
  intro a A b B H
  rw [hot_cosh,hot_cosh]
  apply one_div_le_one_div_of_le (cosh_pos a)
  exact cosh_le_cosh.mpr (by rw [abs_of_nonneg A,abs_of_nonneg B];exact H)
theorem hot_zero:hotProfile 0=1:=by norm_num [hotProfile]
theorem hot_deriv(x:ℝ):HasDerivAt hotPrimitive (hotProfile x) x:=by
  have A:HasDerivAt (fun y:ℝ↦exp (-y)) (exp (-x)*(-1)) x:=
    (hasDerivAt_exp (-x)).comp x ((hasDerivAt_id x).neg)
  have B:=((hasDerivAt_arctan (exp (-x))).comp x A).const_mul (-2)
  convert B using 1
  · rfl
  · unfold hotProfile;ring
theorem primitive_top:Tendsto hotPrimitive atTop (𝓝 0):=by
  have A:Tendsto (fun x:ℝ↦arctan (exp (-x))) atTop (𝓝 (arctan 0)):=
    continuous_arctan.continuousAt.tendsto.comp tendsto_exp_neg_atTop_nhds_zero
  change Tendsto (fun x:ℝ↦(-2)*arctan (exp (-x))) atTop (𝓝 0)
  simpa using A.const_mul (-2)
theorem profile_integral:(∫x in Ioi (0:ℝ),hotProfile x)=π/2:=by
  have H:=integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x (_:x∈Ici (0:ℝ))↦hot_deriv x) (fun x _↦(hot_pos x).le) primitive_top
  rw [H]
  simp [hotPrimitive,arctan_one] <;>ring
theorem profile_scaled_integrable{h:ℝ}(H:0<h):IntegrableOn (fun x:ℝ↦hotProfile (h*x)) (Ioi 0):=by
  apply ((integrableOn_exp_mul_Ioi (show -h<0 by linarith) 0).const_mul 2).mono'
  · unfold hotProfile
    apply Continuous.aestronglyMeasurable
    have A:Continuous (fun x:ℝ↦2*exp (-(h*x))):=by fun_prop
    have B:Continuous (fun x:ℝ↦1+exp (-(h*x))^2):=by fun_prop
    exact A.div B (fun x↦by positivity)
  · exact Eventually.of_forall (fun x↦by
      rw [Real.norm_eq_abs,abs_of_pos (hot_pos _),neg_mul]
      unfold hotProfile
      exact div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
theorem profile_scaled_integral{h:ℝ}(H:0<h):
    (∫x in Ioi (0:ℝ),hotProfile (h*x))=π/(2*h):=by
  rw [integral_comp_mul_left_Ioi hotProfile 0 H,mul_zero,profile_integral,smul_eq_mul]
  ring
theorem profile_grid_sum{h t:ℝ}(H:0<h)(T:0≤t):
    Summable (fun n:ℕ↦hotProfile (h*(t+n))):=by
  have Q:exp (-h)<1:=exp_lt_one_iff.mpr (by linarith)
  have S:Summable (fun n:ℕ↦(2*exp (-h*t))*(exp (-h))^n):=
    (summable_geometric_of_lt_one (exp_pos _).le Q).mul_left _
  apply Summable.of_nonneg_of_le (fun n↦(hot_pos _).le) (fun n↦?_) S
  unfold hotProfile
  have E:exp (-(h*(t+n)))=exp (-h*t)*(exp (-h))^n:=by
    rw [←exp_nat_mul,←exp_add];congr 1;ring
  rw [E]
  exact (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))).trans_eq (by ring)
theorem hot_r_pos(b:ℝ):0<exp (-b):=exp_pos _
theorem hot_r_lt{b:ℝ}(B:0<b):exp (-b)<1:=exp_lt_one_iff.mpr (by linarith)
theorem hot_weight(b:ℝ)(n:ℕ):
    lambda (exp (-b)) (↑(n+1):ℤ)=hotProfile (2*b*((n:ℝ)+1/2))/2:=by
  unfold lambda hotProfile
  rw [level_nat_succ,Nat.mul_comm 2 (2*n+1),pow_mul,←exp_nat_mul]
  have E:((2*n+1:ℕ):ℝ)*(-b)= -(2*b*((n:ℝ)+1/2)):=by push_cast;ring
  rw [E]
  ring
theorem total_midpoint{b:ℝ}(B:0<b):
    total (exp (-b))=∑'n:ℕ,hotProfile (2*b*((n:ℝ)+1/2)):=by
  let e:ℤ≃ℤ:={toFun:=fun p↦p+1,invFun:=fun p↦p-1,left_inv:=by intro p;ring,right_inv:=by intro p;ring}
  let f:ℤ→ℝ:=fun p↦lambda (exp (-b)) (p+1)
  have S:Summable f:=(weight_summable (hot_r_pos b) (hot_r_lt B)).comp_injective e.injective
  unfold total
  rw [←e.tsum_eq (lambda (exp (-b)))]
  change (∑'p:ℤ,f p)=_
  rw [←tsum_nat_add_neg_add_one S]
  have E(n:ℕ):f (n:ℤ)+f (-(↑n+1:ℤ))=hotProfile (2*b*((n:ℝ)+1/2)):=by
    unfold f
    rw [show -(↑n+1:ℤ)+1=1-((n:ℤ)+1) by ring,even_pair]
    rw [←Int.natCast_succ,hot_weight];ring
  simp_rw [E]
#print axioms profile_integral
#print axioms total_midpoint
end AdS5CFT4.Localization.SchurGas
