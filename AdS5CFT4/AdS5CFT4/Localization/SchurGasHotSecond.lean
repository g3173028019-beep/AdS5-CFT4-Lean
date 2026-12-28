import AdS5CFT4.Localization.SchurGasHotPauli
import AdS5CFT4.Localization.SchurGasTrace
/-! # Actual double-occupation exclusion at high temperature
The genuine repeated-mode weight is Tr ρ². Its high-temperature
limit is an independent sech² midpoint integral, normalized using
the exact rank-two canonical identity. No expansion of the
interacting theory is inferred. -/
noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
def hotSecond(x:ℝ):ℝ:=(hotProfile x)^2
def hotSecondPrimitive(x:ℝ):ℝ:=2/(1+exp (-x)^2)
theorem profile_upper(x:ℝ):hotProfile x≤1:=by
  rw [hot_cosh]
  exact div_le_one_of_le₀ (one_le_cosh x) (cosh_pos x).le
theorem hotSecond_upper(x:ℝ):hotSecond x≤hotProfile x:=by
  unfold hotSecond
  nlinarith [mul_nonneg (hot_pos x).le (sub_nonneg.mpr (profile_upper x))]
theorem second_deriv(x:ℝ):HasDerivAt hotSecondPrimitive (hotSecond x) x:=by
  have A:HasDerivAt (fun y:ℝ↦exp (-y)) (exp (-x)*(-1)) x:=
    (hasDerivAt_exp (-x)).comp x ((hasDerivAt_id x).neg)
  have B:HasDerivAt (fun y:ℝ↦1+exp (-y)^2) (2*exp (-x)*(exp (-x)*(-1))) x:=by
    convert (A.pow 2).const_add 1 using 1 <;>ring
  have D:1+exp (-x)^2≠0:=by positivity
  convert (hasDerivAt_const x (2:ℝ)).div B D using 1
  · rfl
  · unfold hotSecond hotProfile
    field_simp [D] <;>ring
theorem second_primitive_top:Tendsto hotSecondPrimitive atTop (𝓝 2):=by
  have H:=((tendsto_exp_neg_atTop_nhds_zero.pow 2).const_add 1)
  have J:Tendsto (fun x:ℝ↦2/(1+exp (-x)^2)) atTop (𝓝 (2/(1+(0:ℝ)^2))):=
    tendsto_const_nhds.div H (by norm_num)
  change Tendsto (fun x:ℝ↦2/(1+exp (-x)^2)) atTop (𝓝 2)
  simpa using J
theorem second_integral:(∫x in Ioi (0:ℝ),hotSecond x)=1:=by
  have H:=integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x (_:x∈Ici (0:ℝ))↦second_deriv x)
    (fun x _↦sq_nonneg (hotProfile x)) second_primitive_top
  rw [H]
  norm_num [hotSecondPrimitive]
theorem second_scaled_integral{h:ℝ}(H:0<h):
    (∫x in Ioi (0:ℝ),hotSecond (h*x))=1/h:=by
  rw [integral_comp_mul_left_Ioi hotSecond 0 H,mul_zero,second_integral,smul_eq_mul,mul_one,one_div]
theorem second_scaled_integrable{h:ℝ}(H:0<h):
    IntegrableOn (fun x:ℝ↦hotSecond (h*x)) (Ioi 0):=by
  apply (profile_scaled_integrable H).mono'
  · have A:Continuous (fun x:ℝ↦2*exp (-(h*x))):=by fun_prop
    have B:Continuous (fun x:ℝ↦1+exp (-(h*x))^2):=by fun_prop
    exact ((A.div B (fun x↦by positivity)).pow 2).aestronglyMeasurable
  · exact Eventually.of_forall (fun x↦by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hotSecond_upper _)
theorem second_grid_sum{h t:ℝ}(H:0<h)(T:0≤t):
    Summable (fun n:ℕ↦hotSecond (h*(t+n))):=
  Summable.of_nonneg_of_le (fun n↦sq_nonneg _) (fun n↦hotSecond_upper _) (profile_grid_sum H T)
theorem second_midpoint{h:ℝ}(H:0<h):
    |(∑'n:ℕ,hotSecond (h*((n:ℝ)+1/2)))-1/h|≤1:=by
  let f:ℝ→ℝ:=fun x↦hotSecond (h*x)
  have A:AntitoneOn f (Ici 0):=by
    intro x X y Y Z
    apply pow_le_pow_left₀ (hot_pos _).le _
    exact hot_anti (mem_Ici.mpr (mul_nonneg H.le X)) (mem_Ici.mpr (mul_nonneg H.le Y)) (mul_le_mul_of_nonneg_left Z H.le)
  have I:=second_scaled_integrable H
  have S:Summable (fun n:ℕ↦f n):=by simpa [f] using second_grid_sum H (show (0:ℝ)≤0 by norm_num)
  have T:Summable (fun n:ℕ↦f ((n:ℝ)+1/2)):=by simpa [f,add_comm] using second_grid_sum H (show (0:ℝ)≤1/2 by norm_num)
  have U:Summable (fun n:ℕ↦f ((n:ℝ)+1)):=by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr S
  have L:(∑'n:ℕ,f ((n:ℝ)+1))≤∫x in Ioi (0:ℝ),f x:=by
    simpa only [Nat.cast_add,Nat.cast_one] using A.tsum_add_one_le_integral I (fun x _↦sq_nonneg (hotProfile (h*x)))
  have R:(∫x in Ioi (0:ℝ),f x)≤∑'n:ℕ,f n:=A.integral_le_tsum S (fun x _↦sq_nonneg (hotProfile (h*x)))
  have C:(∑'n:ℕ,f n)=1+∑'n:ℕ,f ((n:ℝ)+1):=by
    simpa [f,hotSecond,hot_zero,Nat.cast_add] using S.tsum_eq_zero_add
  have M:(∑'n:ℕ,f ((n:ℝ)+1))≤∑'n:ℕ,f ((n:ℝ)+1/2):=by
    apply U.tsum_le_tsum _ T
    intro n
    exact A (mem_Ici.mpr (by positivity : 0≤(n:ℝ)+1/2)) (mem_Ici.mpr (by positivity : 0≤(n:ℝ)+1)) (by linarith)
  have K:(∑'n:ℕ,f ((n:ℝ)+1/2))≤∑'n:ℕ,f n:=by
    apply T.tsum_le_tsum _ S
    intro n
    exact A (mem_Ici.mpr (Nat.cast_nonneg n)) (mem_Ici.mpr (by positivity : 0≤(n:ℝ)+1/2)) (by linarith)
  have E:(∫x in Ioi (0:ℝ),f x)=1/h:=second_scaled_integral H
  rw [←E,abs_le]
  change -(1:ℝ)≤(∑'n:ℕ,f ((n:ℝ)+1/2))-(∫x in Ioi (0:ℝ),f x) ∧ (∑'n:ℕ,f ((n:ℝ)+1/2))-(∫x in Ioi (0:ℝ),f x)≤1
  constructor <;> linarith only [L,R,C,M,K]
theorem second_trace_read{b:ℝ}(B:0<b):
    secondTrace (exp (-b))=(1/2)*(∑'n:ℕ,hotSecond (2*b*((n:ℝ)+1/2))):=by
  let e:ℤ≃ℤ:={toFun:=fun p↦p+1,invFun:=fun p↦p-1,left_inv:=by intro p;ring,right_inv:=by intro p;ring}
  let f:ℤ→ℝ:=fun p↦(lambda (exp (-b)) (p+1))^2
  have S:Summable f:=(squares_summable (hot_r_pos b) (hot_r_lt B)).comp_injective e.injective
  unfold secondTrace
  rw [←e.tsum_eq (fun p:ℤ↦(lambda (exp (-b)) p)^2)]
  change (∑'p:ℤ,f p)=_
  rw [←tsum_nat_add_neg_add_one S,←tsum_mul_left]
  have E(n:ℕ):f (n:ℤ)+f (-(↑n+1:ℤ))=(1/2)*hotSecond (2*b*((n:ℝ)+1/2)):=by
    unfold f
    rw [show -(↑n+1:ℤ)+1=1-((n:ℤ)+1) by ring,even_pair,←Int.natCast_succ,hot_weight]
    unfold hotSecond;ring
  simp_rw [E]
theorem second_trace_error{b:ℝ}(B:0<b):
    |b*secondTrace (exp (-b))-1/4|≤b/2:=by
  rw [second_trace_read B,←mul_assoc]
  have E:=second_midpoint (show 0<2*b by positivity)
  have J:b*(1/2)*(1/(2*b))=1/4:=by field_simp [B.ne'];ring
  rw [←J,←mul_sub,abs_mul,abs_of_nonneg (show 0≤b*(1/2) by positivity)]
  simpa [mul_comm,div_eq_mul_inv] using mul_le_mul_of_nonneg_left E (show 0≤b*(1/2) by positivity)
theorem second_trace_limit:
    Tendsto (fun b:ℝ↦b*secondTrace (exp (-b))) (𝓝[>] 0) (𝓝 (1/4)):=by
  have H:Tendsto (fun b:ℝ↦b/2) (𝓝[>] 0) (𝓝 0):=by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun b:ℝ↦b) (𝓝[>] 0) (𝓝 0)).div_const 2
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _↦dist_nonneg)) _ H
  filter_upwards [self_mem_nhdsWithin] with b B
  rw [Real.dist_eq]
  exact second_trace_error B
theorem rank_two_pauli_correction:
    Tendsto (fun b:ℝ↦(1-2*spectralCanonical 2 (exp (-b))/(total (exp (-b)))^2)/b)
      (𝓝[>] 0) (𝓝 (4/π^2)):=by
  have E:(1/4:ℝ)/(π/4)^2=4/π^2:=by field_simp [Real.pi_ne_zero] <;>ring
  rw [←E]
  have H:=second_trace_limit.div (actual_hot_trace.pow 2) (by positivity)
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with b B
  have P:0<b:=B
  have Q:0<total (exp (-b)):=by rw [←rankOne];exact canonical_positive 1 (hot_r_pos b) (hot_r_lt P)
  change (b*secondTrace (exp (-b)))/(b*total (exp (-b)))^2=(1-2*spectralCanonical 2 (exp (-b))/(total (exp (-b)))^2)/b
  rw [rankTwo (hot_r_pos b) (hot_r_lt P)]
  field_simp [P.ne',Q.ne'] <;>ring
#print axioms second_integral
#print axioms second_trace_limit
#print axioms rank_two_pauli_correction
end AdS5CFT4.Localization.SchurGas
