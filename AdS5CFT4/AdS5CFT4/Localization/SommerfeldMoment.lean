import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # The first Fermi-surface boundary-layer moment
The positive Bose series is integrated absolutely on the actual
half-line. Subtracting its double-frequency version yields the Fermi
moment π²/12; no formal coefficient expansion under the integral. -/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.Sommerfeld

def bose (x : ℝ) := -log (1-exp (-x))
def fermi (x : ℝ) := log (1+exp (-x))

private def mode (a : ℝ) (n : ℕ) (x : ℝ) := exp (-((n:ℝ)+1)*a*x)/((n:ℝ)+1)

private theorem mode_int {a : ℝ} (ha : 0<a) (n : ℕ) :
    IntegrableOn (mode a n) (Ioi 0) ∧ (∫ x in Ioi 0,mode a n x)=(1/((n:ℝ)+1)^2)/a := by
  have h : -((n:ℝ)+1)*a<0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) ha
  refine ⟨(integrableOn_exp_mul_Ioi h 0).div_const _,?_⟩
  unfold mode;rw [integral_div,integral_exp_mul_Ioi h];simp only [mul_zero,exp_zero];field_simp

private theorem series {a x : ℝ} (ha : 0<a) (hx : 0<x) :
    HasSum (fun n ↦ mode a n x) (bose (a*x)) := by
  have p : |exp (-(a*x))|<1 := by rw [abs_of_pos (exp_pos _)];exact exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha hx))
  apply (hasSum_pow_div_log_of_abs_lt_one p).congr_fun
  intro n;unfold mode;rw [←exp_natCast_mul];push_cast;ring_nf

theorem bose_mass {a : ℝ} (ha : 0<a) : (∫ x in Ioi 0,bose (a*x))=π^2/(6*a) := by
  have H : HasSum (fun n : ℕ ↦ 1/((n:ℝ)+1)^2) (π^2/6) := by
    have T := (hasSum_nat_add_iff' 1 (f:=fun n : ℕ ↦ (1:ℝ)/(n:ℝ)^2)).mpr hasSum_zeta_two
    simpa using T
  have S := H.div_const a
  have sn : Summable (fun n : ℕ ↦ ∫ x in Ioi 0,‖mode a n x‖) := by
    apply S.summable.congr;intro n
    have eq : (fun x : ℝ ↦ ‖mode a n x‖)=mode a n := by
      ext x;rw [Real.norm_eq_abs,abs_of_nonneg];unfold mode;positivity
    rw [eq,(mode_int ha n).2]
  have i := hasSum_integral_of_summable_integral_norm (fun n ↦ (mode_int ha n).1) sn
  have f : ∫ x in Ioi 0,(∑' n,mode a n x) = ∫ x in Ioi 0,bose (a*x) := by
    apply setIntegral_congr_fun measurableSet_Ioi;intro x hx;exact (series ha hx).tsum_eq
  rw [f] at i
  simp_rw [(mode_int ha _).2] at i
  exact (i.unique S).trans (by ring)

theorem bose_integrable {a : ℝ} (ha : 0<a) : IntegrableOn (fun x ↦ bose (a*x)) (Ioi 0) := by
  by_contra h
  have e := integral_undef h
  rw [bose_mass ha] at e
  have : 0<π^2/(6*a) := by positivity
  linarith

theorem fermi_integrable : IntegrableOn fermi (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono' (by apply Continuous.aestronglyMeasurable;unfold fermi;fun_prop (disch := intro x;positivity))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have lo : 0≤fermi x := log_nonneg (by linarith [exp_pos (-x)])
  have up := log_le_sub_one_of_pos (by positivity : 0<1+exp (-x))
  rw [Real.norm_eq_abs,abs_of_nonneg lo];unfold fermi;linarith

theorem fermi_mass : (∫ x in Ioi 0,fermi x)=π^2/12 := by
  have e : (∫ x in Ioi 0,fermi x)=∫ x in Ioi 0,bose (1*x)-bose (2*x) := by
    apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
    have pos : 0<1-exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by exact neg_neg_of_pos hx))
    have Q : exp (-(2*x))=exp (-x)^2 := by rw [←exp_natCast_mul];push_cast;ring_nf
    change fermi x=bose (1*x)-bose (2*x)
    unfold fermi bose
    rw [one_mul,Q,show 1-exp (-x)^2=(1-exp (-x))*(1+exp (-x)) by ring,log_mul pos.ne' (by positivity)]
    ring
  rw [e,integral_sub (bose_integrable (by norm_num : (0:ℝ)<1)) (bose_integrable (by norm_num : (0:ℝ)<2)),
    bose_mass (by norm_num : (0:ℝ)<1),bose_mass (by norm_num : (0:ℝ)<2)]
  ring
#print axioms fermi_mass
end AdS5CFT4.Localization.Sommerfeld
