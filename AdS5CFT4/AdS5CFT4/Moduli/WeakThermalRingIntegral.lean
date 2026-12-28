import AdS5CFT4.Moduli.D3ThermalGas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The genuine flat-three-momentum static ring determinant with its
linear mass-squared term subtracted to avoid counting the lower-loop
diagram again. Independent real absolute-integrability and exact
boundary primitive; no phenomenological m³ coefficient is assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.WeakThermal
open Real Set Filter MeasureTheory
open scoped Topology Interval

def residue (t:ℝ):ℝ:=t^2*log (1+1/t^2)-1
def primitive(t:ℝ):ℝ:=(t^3*log (1+1/t^2)-t-2*arctan t)/3

theorem residue_bounds {t:ℝ}(tp:0<t):
    -(1+t^2)⁻¹≤residue t ∧ residue t≤0:=by
  let u:=1+1/t^2
  have up:0<u:=by unfold u;positivity
  have U:log u≤u-1:=log_le_sub_one_of_pos up
  have L:=log_le_sub_one_of_pos (inv_pos.2 up)
  rw [log_inv] at L
  have E:1-u⁻¹=1/(1+t^2):=by
    unfold u
    field_simp [tp.ne',show 1+t^2≠0 by positivity] <;>ring
  have J:0≤t^2:=sq_nonneg _
  constructor
  · have h:=mul_le_mul_of_nonneg_left (show 1-u⁻¹≤log u by linarith) J
    rw [E] at h
    have Q:t^2/(1+t^2)-1= -(1+t^2)⁻¹:=by
      field_simp [show 1+t^2≠0 by positivity] <;>ring
    unfold residue
    change -(1+t^2)⁻¹≤t^2*log u-1
    rw [←Q]
    rw [div_eq_mul_inv]
    exact sub_le_sub_right (by simpa only [one_div] using h) 1
  · have h:=mul_le_mul_of_nonneg_left U J
    have E:t^2*(u-1)=1:=by unfold u;field_simp [tp.ne'] <;>ring
    rw [E] at h
    change t^2*log u-1≤0
    linarith

theorem residue_norm_bound {t:ℝ}(tp:0≤t):‖residue t‖≤(1+t^2)⁻¹:=by
  rcases eq_or_lt_of_le tp with h|h
  · simp [←h,residue]
  · obtain ⟨L,H⟩:=residue_bounds h
    rw [Real.norm_eq_abs,abs_of_nonpos H]
    linarith

theorem residue_integrable:IntegrableOn residue (Ioi (0:ℝ)):=by
  have M:Measurable residue:=by unfold residue;fun_prop
  apply integrable_inv_one_add_sq.integrableOn.mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  exact residue_norm_bound ht.le

theorem primitive_jet {t:ℝ}(tp:0<t):HasDerivAt primitive (residue t) t:=by
  have J:HasDerivAt (fun x:ℝ=>1/x^2) (-2/t^3) t:=by
    apply ((hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_id t).fun_pow 2) (pow_ne_zero 2 tp.ne')).congr_deriv
    simp only [id_eq,zero_mul,mul_one,zero_sub]
    field_simp [tp.ne'] <;>ring
  have L:= (J.const_add 1).log (show 1+1/t^2≠0 by positivity)
  have K:=((hasDerivAt_id t).fun_pow 3).fun_mul L
  unfold primitive
  apply ((((K.fun_sub (hasDerivAt_id t)).fun_sub ((hasDerivAt_arctan t).const_mul 2))).div_const 3).congr_deriv
  unfold residue
  simp only [id_eq]
  field_simp [tp.ne',show 1+t^2≠0 by positivity,show 1+1/t^2≠0 by positivity] <;>ring

theorem primitive_identity(t:ℝ):primitive t=(t*residue t-2*arctan t)/3:=by
  unfold primitive residue;ring

theorem primitive_cont0:ContinuousWithinAt primitive (Ici 0) 0:=by
  have J:Tendsto (fun t:ℝ=>t*residue t) (𝓝[Ici 0] 0) (𝓝 0):=by
    apply squeeze_zero_norm' _ (show Tendsto (fun t:ℝ=>t) (𝓝[Ici 0] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h:0≤t:=ht
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg h]
    calc
      _≤t*(1+t^2)⁻¹:=mul_le_mul_of_nonneg_left (residue_norm_bound h) h
      _≤t*1:=mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])) h
      _=_:=mul_one _
  have A:Tendsto arctan (𝓝[Ici (0:ℝ)] 0) (𝓝 0):=by
    have C:ContinuousWithinAt arctan (Ici (0:ℝ)) 0:=continuous_arctan.continuousAt.continuousWithinAt
    simpa only [arctan_zero] using C.tendsto
  have E:primitive 0=0:=by simp [primitive]
  rw [ContinuousWithinAt,E]
  have L:=((J.sub (A.const_mul 2)).div_const 3)
  norm_num at L
  apply L.congr'
  filter_upwards with t
  exact (primitive_identity t).symm

theorem primitive_top:Tendsto primitive atTop (𝓝 (-π/3)):=by
  have J:Tendsto (fun t:ℝ=>t*residue t) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ (tendsto_inv_atTop_zero : Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos ht]
    apply (mul_le_mul_of_nonneg_left (residue_norm_bound ht.le) ht.le).trans
    rw [←div_eq_mul_inv,←one_div]
    apply (div_le_div_iff₀ (by positivity) ht).mpr
    nlinarith only [sq_nonneg t]
  have A:=tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have H:=((J.sub (A.const_mul 2)).div_const 3)
  have E:(0-2*(π/2))/3= -π/3:=by ring
  rw [E] at H
  apply H.congr'
  filter_upwards with t
  exact (primitive_identity t).symm

theorem actual_unit_integral:(∫t in Ioi (0:ℝ),residue t)= -π/3:=by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto primitive_cont0
    (fun _ ht=>primitive_jet ht) residue_integrable primitive_top]
  simp [primitive]

def ringIntegrand(m p:ℝ):ℝ:=p^2*log (1+m^2/p^2)-m^2

theorem actual_mass_scale {m:ℝ}(mp:0<m)(p:ℝ):
    ringIntegrand m p=m^2*residue (p/m):=by
  by_cases h:p=0
  · subst p; simp [ringIntegrand,residue]
  · unfold ringIntegrand residue
    have H:(1:ℝ)+(m^2/p^2)=1+1/(p/m)^2:=by field_simp [mp.ne',h] <;>ring
    rw [H]
    field_simp [mp.ne'] <;>ring

theorem actual_ring_integral {m:ℝ}(mp:0≤m):
    (∫p in Ioi (0:ℝ),ringIntegrand m p)= -π*m^3/3:=by
  rcases eq_or_lt_of_le mp with h|h
  · subst m;simp [ringIntegrand]
  · simp_rw [actual_mass_scale h]
    rw [integral_const_mul]
    simp_rw [div_eq_mul_inv,mul_comm _ m⁻¹]
    rw [integral_comp_mul_left_Ioi _ 0 (inv_pos.2 h),smul_eq_mul,inv_inv,mul_zero,actual_unit_integral]
    ring

def ringFreeEnergy(T m:ℝ):ℝ:=T/(4*π^2)*∫p in Ioi (0:ℝ),ringIntegrand m p

theorem actual_ring_free_energy (T:ℝ){m:ℝ}(mp:0≤m):
    ringFreeEnergy T m= -T*m^3/(12*π):=by
  rw [ringFreeEnergy,actual_ring_integral mp]
  field_simp [pi_ne_zero] <;>ring

#print axioms residue_integrable
#print axioms actual_unit_integral
#print axioms actual_ring_free_energy
end AdS5CFT4.Moduli.WeakThermal
