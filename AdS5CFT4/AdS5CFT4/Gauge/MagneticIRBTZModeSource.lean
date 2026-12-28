import AdS5CFT4.Gauge.MagneticIRBTZMode
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Actual normalizable gauge potential for the selected exact EF
mode. Fix the constant gauge source by integrating from the true UV
endpoint, rather than assuming a zero boundary value for A_v. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticIR.Wave
open Real Set Filter MeasureTheory
open scoped Topology

def A (ell H nu r:ℝ):ℝ:=-(∫ t in Ioi r,af ell H nu t)
def C (H nu mu r:ℝ):ℝ:= -profile H nu r/mu

theorem af_cont {ell H nu r:ℝ} (hr:0<r) (hH:0<H) : ContinuousAt (af ell H nu) r := by
  have a:=((continuousAt_id (x:=r)).add continuousAt_const).rpow_const
    (Or.inl (show r+H≠0 by positivity)) (p:=-nu)
  exact (continuousAt_const.div continuousAt_id hr.ne').mul a

theorem af_meas (ell H nu:ℝ) : Measurable (af ell H nu) := by
  unfold af profile
  fun_prop

theorem af_integrable {ell H nu R:ℝ} (he:0<ell) (hH:0<H) (hn:0<nu) (hR:0<R) :
    IntegrableOn (af ell H nu) (Ioi R) := by
  have a:= (integrableOn_Ioi_rpow_of_lt (a:=-nu-1) (by linarith) hR).const_mul ell
  apply a.mono' (af_meas ell H nu).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hpos:=hR.trans ht
  have h0:0≤af ell H nu t:=by unfold af profile;positivity
  rw [Real.norm_eq_abs,abs_of_nonneg h0]
  calc
    af ell H nu t ≤ ell/t*t^(-nu):=by
      unfold af profile
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hpos (by linarith) (neg_nonpos.mpr hn.le)) (by positivity)
    _ = ell*t^(-nu-1):=by
      rw [show -nu-1=-nu+(-1) by ring,rpow_add hpos,rpow_neg_one]
      ring

theorem actual_A_jet {ell H nu r:ℝ} (he:0<ell) (hH:0<H) (hn:0<nu) (hr:0<r) :
    HasDerivAt (A ell H nu) (af ell H nu r) r := by
  have J:=af_integrable he hH hn hr
  have E:(A ell H nu)=ᶠ[𝓝 r]
      (fun t=>A ell H nu r+∫ y in r..t,af ell H nu y):=
    (eventually_gt_nhds hr).mono fun t ht=>by
    dsimp only [A]
    rw [←intervalIntegral.integral_Ioi_sub_Ioi' J (af_integrable he hH hn ht)]
    ring
  have S:=af_cont (ell:=ell) (nu:=nu) hr hH
  have h:IntervalIntegrable (af ell H nu) volume r r:=by simp
  have d:=((intervalIntegral.integral_hasDerivAt_right (a:=r) (b:=r) h
    (af_meas ell H nu).aestronglyMeasurable.stronglyMeasurableAtFilter S).const_add
    (A ell H nu r))
  exact d.congr_of_eventuallyEq E

theorem actual_C_jet {H nu mu r:ℝ} (hm:mu≠0) (hp:0<r+H) :
    HasDerivAt (C H nu mu) (bf H nu mu r) r := by
  apply ((profile_jet (nu:=nu) hp).neg.div_const mu).congr_deriv
  unfold bf
  field_simp [hm,hp.ne']

theorem actual_electric {ell H nu mu r:ℝ} (hm:mu≠0) :
    ef ell H nu mu r = decay ell H nu*C H nu mu r := by
  unfold ef C
  ring

theorem UV_A (ell H nu:ℝ) : Tendsto (A ell H nu) atTop (𝓝 0) := by
  have h:= (tendsto_integral_Ioi_zero (f:=af ell H nu) (μ:=volume) (l:=atTop)
    tendsto_id).neg
  change Tendsto (fun r=>-(∫ t in Ioi r,af ell H nu t)) atTop (𝓝 0)
  simpa using h

theorem UV_profile {nu:ℝ} (hn:0<nu) (H:ℝ) : Tendsto (profile H nu) atTop (𝓝 0) := by
  have T:Tendsto (fun r:ℝ=>r+H) atTop atTop:=tendsto_atTop_add_const_right _ H tendsto_id
  exact (tendsto_rpow_neg_atTop hn).comp T

theorem UV_C {nu:ℝ} (hn:0<nu) (H mu:ℝ) : Tendsto (C H nu mu) atTop (𝓝 0) := by
  have h:=((UV_profile hn H).neg.div_const mu)
  change Tendsto (fun r=> -profile H nu r/mu) atTop (𝓝 0)
  simpa using h

theorem actual_mode_field {ell H nu mu r W:ℝ} (he:0<ell) (hr:0<r) (hH:0<H)
    (hn:0<nu) (hm:mu≠0) (hw:0<W) (hmu:nu^2=(mu*ell)^2)
    (B v x:ℝ) :
    rawF (decay ell H nu) B (A ell H nu) (C H nu mu) v r x =
      fullField (amp (decay ell H nu) v*af ell H nu r)
        (amp (decay ell H nu) v*bf H nu mu r)
        (amp (decay ell H nu) v*ef ell H nu mu r) B ∧
    waveEq ell H W B mu (decay ell H nu) (af ell H nu) (bf H nu mu) (ef ell H nu mu) v r := by
  refine ⟨?_,actual_EF_mode he hr hH hm hw hmu B v⟩
  rw [true_wave_F (actual_A_jet he hH hn hr) (actual_C_jet hm (by positivity)),actual_electric hm]
  congr 1
  ring

#print axioms actual_A_jet
#print axioms UV_A
#print axioms actual_mode_field
end AdS5CFT4.Gauge.MagneticIR.Wave
