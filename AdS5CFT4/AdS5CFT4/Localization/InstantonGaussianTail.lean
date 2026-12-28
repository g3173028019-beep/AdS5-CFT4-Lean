import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic
/-! # Complementary Gaussian tail and the real change of variables
`erfc` uses its defining integral, not a postulated special-function ODE.
The second identity is the Schwinger integral on a true infinite half-line. -/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.InstantonGaussianTail

def G (z : ℝ) := exp (-z^2)
def tail (q : ℝ) := ∫ z in Ioi q,G z
def erfc (q : ℝ) := 2/sqrt π*tail q

theorem ig : Integrable G := by change Integrable (fun x : ℝ ↦exp (-x^2));simpa using integrable_exp_neg_mul_sq (b:=1) zero_lt_one
@[fun_prop] theorem cg : Continuous G := by unfold G;fun_prop

theorem dtail (q : ℝ) : HasDerivAt tail (-G q) q := by
  have H : tail = fun q ↦tail 0-∫ z in (0:ℝ)..q,G z := by
    funext q;have E := intervalIntegral.integral_interval_add_Ioi (a:=0) (b:=q) ig.integrableOn ig.integrableOn
    unfold tail;linarith
  rw [H];exact (intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 q) cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt).const_sub _

theorem recurrence {q : ℝ} (hq : 0<q) : (∫ z in Ioi q,G z/z^2)=G q/q-2*tail q := by
  have d (x : ℝ) (hx : x∈Ici q) : HasDerivAt (fun z ↦G z/z) (-2*G x-G x/x^2) x := by
    have hx' := hq.trans_le hx
    apply (((((hasDerivAt_id' x).pow 2).neg).exp).div (hasDerivAt_id' x) hx'.ne').congr_deriv
    simp only [Pi.neg_apply,Pi.pow_apply];unfold G;field_simp [hx'.ne'];ring
  have T : Tendsto (fun z ↦G z/z) atTop (𝓝 0) := by
    have H : Tendsto (fun z : ℝ ↦1/z) atTop (𝓝 0) := by simpa [one_div] using tendsto_inv_atTop_zero (𝕜:=ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz;unfold G;positivity
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz;gcongr;unfold G;exact exp_le_one_iff.2 (neg_nonpos.mpr (sq_nonneg _))
  have E := integral_Ioi_of_hasDerivAt_of_nonpos' d (fun x hx ↦by have : 0<G x := exp_pos _;exact sub_nonpos.mpr (by have := div_nonneg this.le (sq_nonneg x);linarith)) T
  have I : IntegrableOn (fun z ↦G z/z^2) (Ioi q) := by
    apply (ig.integrableOn.div_const (q^2)).mono' (by apply Measurable.aestronglyMeasurable;unfold G;fun_prop)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi q))] with z hz
    rw [norm_eq_abs,abs_of_nonneg (show 0≤G z/z^2 by unfold G;positivity)];have := hz.out;unfold G;gcongr
  rw [integral_sub (ig.integrableOn.const_mul (-2:ℝ)) I,integral_const_mul] at E;unfold tail;linarith

def C (q u : ℝ) := exp (-u)/((1+u/q^2)*sqrt (1+u/q^2))

theorem chart {q : ℝ} (hq : 0<q) :
    (∫ u in Ioi (0:ℝ),C q u)=2*q^3*exp (q^2)*(G q/q-2*tail q) := by
  let p := fun z : ℝ ↦ z^2-q^2
  have imageP : p '' Ioi q=Ioi 0 := by
    ext u;constructor
    · rintro ⟨z,hz,rfl⟩;change 0<z^2-q^2;have := hz.out;nlinarith
    · intro hu;have A := hu.out;let z := sqrt (u+q^2)
      have E : z^2=u+q^2 := Real.sq_sqrt (by positivity)
      exact ⟨z,show q<z by have := Real.sqrt_nonneg (u+q^2);dsimp [z] at *;nlinarith,by dsimp [p];linarith⟩
  have D (z : ℝ) (hz : z∈Ioi q) : HasDerivWithinAt p (2*z) (Ioi q) z := by
    apply HasDerivAt.hasDerivWithinAt;convert (((hasDerivAt_id' z).pow 2).sub_const (q^2)) using 1;simp
  have I : InjOn p (Ioi q) := by intro x hx z hz E;change x^2-q^2=z^2-q^2 at E;have := hx.out;have := hz.out;nlinarith
  have E := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi D I (C q)
  rw [imageP] at E;rw [←recurrence hq,E,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro z hz;have zp := hq.trans hz;have h := hz.out
  change |2*z| * C q (z^2-q^2)=_;rw [abs_of_pos (by positivity)]
  have L : 1+(z^2-q^2)/q^2=(z/q)^2 := by field_simp [hq.ne'];ring
  unfold C G;rw [L,Real.sqrt_sq (by positivity),show -(z^2-q^2)=q^2+(-z^2) by ring,exp_add]
  field_simp [hq.ne',zp.ne'] <;> ring
#print axioms chart
end AdS5CFT4.Localization.InstantonGaussianTail
