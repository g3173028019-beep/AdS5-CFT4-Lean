import AdS5CFT4.SUSY.CalorimeterWardMoments
import AdS5CFT4.SUSY.OneLoopLogSeries
import Mathlib.NumberTheory.ZetaValues

/-! # A finite, nonzero angular moment and the endpoint completion class
Smearing by z(1−z) removes both detector endpoints. The physical weak
box gives π²/24, tree AdS gives 1/12, while two-body Born gives zero.
A Lipschitz test may be subtracted by its endpoint interpolant; the
two conservation moments then fix any residual δ₀,δ₁ ambiguity in
this extension class (not arbitrary higher contact derivatives). -/
open Real Set MeasureTheory Filter
noncomputable section
namespace AdS5CFT4.SUSY.Calorimeter
open OneLoopLC Detector
abbrev μ:Measure ℝ:=volume.restrict (Ioo 0 1)
def W (z:ℝ):= -log (1-z)/(4*z^2*(1-z))
def smoothWeight (z:ℝ):=z*(1-z)
def m (n:ℕ)(z:ℝ):=z^n/((n:ℝ)+1)

theorem moment_term (n:ℕ):(∫z,m n z ∂μ)=1/(n+1:ℝ)^2:=by
  change (∫z in Ioo (0:ℝ) 1,m n z)=_
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  unfold m;rw [intervalIntegral.integral_div,integral_pow];push_cast;simp only [one_pow,zero_pow (by omega : n+1 ≠ 0),sub_zero];field_simp <;>ring

theorem positive_term (n:ℕ){z:ℝ}(p:0≤z):0≤m n z:=div_nonneg (pow_nonneg p n) (by positivity)
theorem open_log {z:ℝ}(p:0<z)(h:z<1):
    HasSum (fun n↦m n z) (-log (1-z)/z):=by
  have H:=lin p.le h
  have T:HasSum (fun n:ℕ↦OneLoopLC.seq c1 z (n+1)) (L z):=by
    have R:HasSum (fun n:ℕ↦OneLoopLC.seq c1 z (n+1)) (L z-∑j∈Finset.range 1,OneLoopLC.seq c1 z j):=(hasSum_nat_add_iff' 1).mpr H
    simpa [OneLoopLC.seq,c1] using R
  apply (T.div_const z).congr_fun;intro n;unfold OneLoopLC.seq c1 m
  rw [pow_succ];push_cast;field_simp [p.ne']

theorem log_moment:(∫z,-log (1-z)/z ∂μ)=π^2/6:=by
  have I(n:ℕ):Integrable (m n) μ:=Integrable.of_integral_ne_zero (by rw [moment_term];positivity)
  have N(n:ℕ):(∫z,‖m n z‖ ∂μ)=1/(n+1:ℝ)^2:=by
    rw [←moment_term];apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with z p
    exact Real.norm_of_nonneg (positive_term n p.1.le)
  have H:HasSum (fun n:ℕ↦1/(n+1:ℝ)^2) (π^2/6):=by
    have T:=(hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using T
  have K:=hasSum_integral_of_summable_integral_norm I (by simp only [N];exact H.summable)
  simp only [moment_term] at K;rw [H.unique K]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with z p
  exact (open_log p.1 p.2).tsum_eq.symm

theorem smear_weak:(∫z,W z*smoothWeight z ∂μ)=π^2/24:=by
  calc _=∫z,(1/4:ℝ)*(-log (1-z)/z) ∂μ:=by
         apply integral_congr_ae
         filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with z p
         unfold W smoothWeight;field_simp [p.1.ne',(sub_pos.mpr p.2).ne'] <;>ring
       _=_:=by rw [integral_const_mul,log_moment];ring

theorem smear_strong:(∫z,(1/2:ℝ)*smoothWeight z ∂μ)=1/12:=by
  change (∫z in Ioo (0:ℝ) 1,_)=_
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  have E(z:ℝ):(1/2:ℝ)*smoothWeight z=(1/2)*(z^1-z^2):=by unfold smoothWeight;ring
  simp_rw [E];rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub ((by fun_prop : Continuous (fun x:ℝ↦x^1)).intervalIntegrable ..) ((by fun_prop : Continuous (fun x:ℝ↦x^2)).intervalIntegrable ..),integral_pow,integral_pow];norm_num

theorem actual_moments:(∫z,(eec weak z).re*smoothWeight z ∂μ)=π^2/24 ∧
    (∫z,(eec sg z).re*smoothWeight z ∂μ)=1/12:=by
  rw [←smear_weak,←smear_strong];constructor <;>apply integral_congr_ae <;>
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with z p
  · rw [(calorimeters p.1 p.2).1];unfold W;norm_cast
  · rw [(calorimeters p.1 p.2).2];norm_num

def remn (f:ℝ→ℝ)(z:ℝ):=f z-((1-z)*f 0+z*f 1)
theorem remainder {z:ℝ}(p:0≤z)(h:z≤1)(f:ℝ→ℝ)(K:ℝ)
    (H:∀x∈Icc (0:ℝ) 1,∀y∈Icc (0:ℝ) 1,|f x-f y|≤K*|x-y|):
    |remn f z|≤2*K*smoothWeight z:=by
  have A:=H z ⟨p,h⟩ 0 ⟨le_rfl,zero_le_one⟩;simp [abs_of_nonneg p] at A
  have B:=H z ⟨p,h⟩ 1 ⟨zero_le_one,le_rfl⟩;rw [abs_of_nonpos (sub_nonpos.mpr h)] at B
  have E:remn f z=(1-z)*(f z-f 0)+z*(f z-f 1):=by unfold remn;ring
  rw [E];apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg p];unfold smoothWeight
  nlinarith only [mul_le_mul_of_nonneg_left A (sub_nonneg.mpr h),mul_le_mul_of_nonneg_left B p]



#print axioms actual_moments
#print axioms remainder
end AdS5CFT4.SUSY.Calorimeter
