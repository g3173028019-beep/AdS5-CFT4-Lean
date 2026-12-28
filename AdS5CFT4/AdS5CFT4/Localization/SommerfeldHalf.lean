import AdS5CFT4.Localization.FermiFilling
import AdS5CFT4.Localization.SommerfeldMoment
import AdS5CFT4.Localization.CanonicalEntropy

/-! # First controlled Sommerfeld correction to the true planar Λ^(N/2) loop
At half-filling the exact chemical potential is zero for every coupling.
Rescale the actual semicircle Fermi layer on its true moving support and
dominate by the integrable thermal kernel. The 1/√λ coefficient here
is a gauge-model prediction, not a higher-derivative probe calculation. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.Sommerfeld
open D5Flux D5Occupation D5Dictionary CanonicalObservable

theorem soft_hinge {b : ℝ} (hb : 0<b) (x : ℝ) :
    soft b x=max x 0+fermi (b*|x|)/b := by
  unfold soft fermi
  by_cases hx : 0≤x
  · rw [max_eq_left hx,abs_of_nonneg hx]
    have e : 1+exp (b*x)=exp (b*x)*(1+exp (-(b*x))) := by rw [mul_add,mul_one,←exp_add];simp;ring
    rw [e,log_mul (exp_pos _).ne' (by positivity),log_exp];field_simp
  · rw [max_eq_right (le_of_not_ge hx),abs_of_nonpos (le_of_not_ge hx)]
    simp

def layer (b v : ℝ) := sqrt (1-(v/b)^2)*fermi v

theorem layer_limit : Tendsto (fun b ↦ ∫ x in Ioi 0,layer b x) atTop (𝓝 (π^2/12)) := by
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ)))
    (l:=(atTop : Filter ℝ)) (F:=layer) (f:=fermi) fermi
    (Eventually.of_forall (fun b ↦ by apply Continuous.aestronglyMeasurable;unfold layer fermi;fun_prop (disch := intro x;positivity)))
    ?_ fermi_integrable ?_
  · rwa [fermi_mass] at H
  · filter_upwards with b
    filter_upwards with v
    have h : 0≤fermi v := log_nonneg (by linarith [exp_pos (-v)])
    have p : sqrt (1-(v/b)^2)≤1 := by simpa using Real.sqrt_le_sqrt (show 1-(v/b)^2≤1 by nlinarith [sq_nonneg (v/b)])
    rw [layer,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sqrt_nonneg _) h)]
    exact (mul_le_mul_of_nonneg_right p h).trans_eq (one_mul _)
  · filter_upwards with v
    have q := (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul v
    simp only [mul_zero,←div_eq_mul_inv] at q
    have H := (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x:= (1:ℝ))).sub (q.pow 2))
    simpa only [layer,zero_pow (by decide : (2:ℕ)≠0),sub_zero,sqrt_one,one_mul,Function.comp_apply] using H.mul_const (fermi v)

theorem scaled_layer {b : ℝ} (hb : 0<b) :
    b*angular 0 π (fun x ↦ fermi (b*|x|))=(4/π)*∫ v in Ioi 0,layer b v := by
  let h := fun y : ℝ ↦ sqrt (4-y^2)*fermi (b*|y/2|)
  have C : Continuous h := by unfold h fermi;fun_prop (disch := intro x;positivity)
  have Z : (∫ x in (0:ℝ)..2,h x)=∫ x in (-2:ℝ)..0,h x := by
    have R := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=2) h
    simp only [neg_zero] at R
    convert R using 2 with x
    funext x;unfold h;rw [neg_sq,neg_div,abs_neg]
  have H : (∫ x in (-2:ℝ)..2,h x)=2*(∫ x in (0:ℝ)..2,h x) := by
    rw [←intervalIntegral.integral_add_adjacent_intervals (b:=(0:ℝ)) (C.intervalIntegrable ..) (C.intervalIntegrable ..),←Z];ring
  have root (y : ℝ) : sqrt (4-y^2)=2*sqrt (1-(y/2)^2) := by
    rw [show 4-y^2=4*(1-(y/2)^2) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)];norm_num
  have ch : (∫ x in (0:ℝ)..2,h x)=2*((b/2)⁻¹*(∫ v in (0:ℝ)..b,layer b v)) := by
    calc
      _=∫ x in (0:ℝ)..2,2*layer b ((b/2)*x) := by
        apply intervalIntegral.integral_congr;intro x hx
        rw [uIcc_of_le (by norm_num : (0:ℝ)≤2)] at hx
        change h x=2*layer b ((b/2)*x)
        unfold h layer
        rw [abs_of_nonneg (by linarith [hx.1] : 0≤x/2),root,
          show b/2*x/b=x/2 by field_simp,show b*(x/2)=b/2*x by ring];ring
      _=_ := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ (by positivity : b/2≠0)]
        simp
  have tr : (∫ v in Ioi 0,layer b v)=∫ v in (0:ℝ)..b,layer b v := by
    rw [intervalIntegral.integral_of_le hb.le]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s:=Ioc 0 b) measurableSet_Ioi (fun _ hx ↦ hx.1)
    intro x hx
    have h : b<x := by have z:=hx.2;change ¬(0<x ∧ x≤b) at z;have p:=hx.1;change 0<x at p;by_contra! bad;exact z ⟨p,bad⟩
    have d : 1≤x/b := (le_div_iff₀ hb).mpr (by linarith)
    unfold layer;rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg (x/b-1)]),zero_mul]
  rw [angular_semicircle _ (by unfold fermi;fun_prop (disch := intro x;positivity)),tr]
  change b*(1/(2*π)*(∫ x in (-2:ℝ)..2,h x))=_
  rw [H,ch];field_simp;ring

theorem free_layer {b : ℝ} (hb : 0<b) : b^2*(free b (1/2)-2/(3*π))=(4/π)*(∫ v in Ioi 0,layer b v) := by
  have q := canonical_exact (θ:=π/2) (by constructor <;> linarith [pi_pos])
  simp only [cos_pi_div_two,canonical,mul_zero,zero_add,moment_value,sin_pi_div_two,one_pow,mul_one] at q
  have E (x : ℝ) : sin x^2*soft b (cos x)=sin x^2*hinge 0 (cos x)+(sin x^2*fermi (b*|cos x|))/b := by
    rw [soft_hinge hb];simp [hinge];ring
  have F : free b (1/2)=2/(3*π)+angular 0 π (fun x ↦ fermi (b*|x|))/b := by
    rw [half_free hb,←q]
    unfold angular;simp_rw [E]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_div];ring
    all_goals apply Continuous.intervalIntegrable;first | unfold hinge | unfold fermi
    all_goals fun_prop (disch := intro x;positivity)
  rw [F,←scaled_layer hb];field_simp;ring

theorem first_sommerfeld : Tendsto (fun b : ℝ ↦ b^2*(free b (1/2)-2/(3*π))) atTop (𝓝 (π/3)) := by
  have h := layer_limit.const_mul (4/π)
  rw [show 4/π*(π^2/12)=π/3 by field_simp;ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb using (free_layer hb).symm
#print axioms first_sommerfeld
end AdS5CFT4.Localization.Sommerfeld
