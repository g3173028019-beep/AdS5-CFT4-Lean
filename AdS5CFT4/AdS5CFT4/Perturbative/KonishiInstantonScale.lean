import AdS5CFT4.Perturbative.KonishiInstantonReadout
/-! # Actual separation-scale dependence and the logarithmic cutoff

The normalized logarithm readout is not just a formal log in an arbitrary
cutoff parameter: scaling of the literal center and size integrals ties
T to log(separation/cutoff)..
-/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiInstanton
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten (E4 E)
open AdS5CFT4.Protected.Witten.MaxwellSource (scalar scalarL1 radial_mass)
open scoped Topology

theorem full_scale {s r : ℝ} (hs : 0<s) (hr : 0<r) (y x : E4) :
    full (s*r) (s•y) (s•x)=full r y x/s^16 := by
  have A (v : E4) : D (s*r) (s•v)=s^2*D r v := by
    rw [D,D,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    ring
  rw [full,←smul_sub,A,A,full]
  have B (v : E4) : D r v≠0 := by unfold D;positivity
  field_simp [hs.ne',B] <;> ring

theorem center_scale {s r : ℝ} (hs : 0<s) (hr : 0<r) (y : E4) :
    (∫ x:E4,full (s*r) (s•y) x)=(∫ x:E4,full r y x)/s^12 := by
  have H := Measure.integral_comp_smul_of_nonneg volume (full (s*r) (s•y)) s (hR:=hs.le)
  have R : Module.finrank ℝ E4=4 := by simp [E4,E]
  simp_rw [full_scale hs hr,integral_div,R,smul_eq_mul] at H
  field_simp [hs.ne'] at H ⊢
  nlinarith only [H]

def scaledCutoff (y : E4) (s T : ℝ) :=
  ∫ r in s*exp (-T)..s,(∫ x:E4,full r (s•y) x)/r

theorem physical_scale {s T : ℝ} (hs : 0<s) (hT : 0<T) (y : E4) :
    scaledCutoff y s T=cutoff y T/s^12 := by
  let f (r : ℝ) := (∫ x:E4,full r (s•y) x)/r
  have S := intervalIntegral.smul_integral_comp_mul_left (a:=exp (-T)) (b:=1) f s
  rw [mul_one,smul_eq_mul] at S
  change s*(∫ r in exp (-T)..1,f (s*r))=scaledCutoff y s T at S
  have J : (∫ r in exp (-T)..1,f (s*r))=(1/s^13)*cutoff y T := by
    rw [cutoff,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (exp_le_one_iff.mpr (by linarith))] at hr
    have hp : 0<r := (exp_pos _).trans_le hr.1
    change (∫ x:E4,full (s*r) (s•y) x)/(s*r)=_
    rw [center_scale hs hp]
    field_simp [hs.ne',hp.ne'] <;> ring
  rw [←S,J]
  field_simp [hs.ne'] <;> ring

theorem normalized_physical_scale {s T : ℝ} (hs : 0<s) (hT : 0<T)
    {y : E4} (hy : y≠0) (g : ℝ) :
    measureWeight g*(profileWeight g)^2*‖s•y‖^8*scaledCutoff y s T/born ‖s•y‖=
      ratio g y T := by
  rw [physical_scale hs hT,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  unfold ratio born
  have h := (norm_pos_iff.mpr hy).ne'
  field_simp [hs.ne',h,pi_ne_zero] <;> ring

#print axioms center_scale
#print axioms physical_scale
#print axioms normalized_physical_scale
end AdS5CFT4.Perturbative.KonishiInstanton
