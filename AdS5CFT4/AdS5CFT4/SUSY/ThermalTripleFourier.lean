import AdS5CFT4.SUSY.ThermalTripleCutoff
/-! Literal two-frequency modulation of the true normalized thermal
three-point correlation. Signed complex weights are allowed:
absolute summability suffices for each successive finite-time integral,
and the genuine Cesàro kernels factor in the two independent transition
gaps. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalTriple
open Real Filter Set MeasureTheory intervalIntegral BigOperators
open scoped Topology Interval
open AdS5CFT4.SUSY.ThermalLehmann (oscillation oscillation_add oscillation_norm continuous_oscillation
  atomAverage atomAverage_norm actual_atom_limit)

theorem actual_weighted_average(w:Triple→ℂ)(W:Summable (fun p=>‖w p‖))
    (ω:Triple→ℝ)(T:ℝ)(hT:0≤T):
    T⁻¹ • (∫t in 0..T,∑'p,w p*oscillation (ω p) t)=∑'p,w p*atomAverage (ω p) T:=by
  have E:(∫t in 0..T,∑'p,w p*oscillation (ω p) t)=∑'p,∫t in 0..T,w p*oscillation (ω p) t:=by
    simp only [intervalIntegral.integral_of_le hT]
    symm
    apply integral_tsum_of_summable_integral_norm
    · intro p
      exact ((continuous_const.mul (continuous_oscillation (ω p))).intervalIntegrable 0 T).1
    · have H(p:Triple):∫t,‖w p*oscillation (ω p) t‖ ∂(volume.restrict (Ioc 0 T))=
          (volume.restrict (Ioc 0 T)).real univ*‖w p‖:=by
        simp [norm_mul,oscillation_norm,MeasureTheory.integral_const,smul_eq_mul]
      simp_rw [H]
      exact W.mul_left _
  rw [E,←tsum_const_smul'']
  apply tsum_congr
  intro p
  rw [atomAverage,intervalIntegral.integral_const_mul]
  simp only [Algebra.smul_def]
  ring

def modCell(d:Data)(ν μ:ℝ)(p:Triple)(t u:ℝ):ℂ:=
  weight d p*oscillation (gap1 d p-ν) t*oscillation (gap2 d p-μ) u

def shiftedCorrelation(d:Data)(ν μ t u:ℝ):ℂ:=
  oscillation (-ν) t*oscillation (-μ) u*correlator d t u

lemma literal_modulated(d:Data)(ν μ t u:ℝ):
    shiftedCorrelation d ν μ t u=∑'p,modCell d ν μ p t u:=by
  unfold shiftedCorrelation correlator
  rw [←tsum_mul_left]
  apply tsum_congr
  intro p
  unfold modCell cell
  rw [sub_eq_add_neg,sub_eq_add_neg,oscillation_add,oscillation_add]
  ring

def doubleAverage(d:Data)(ν μ T:ℝ):ℂ:=
  T⁻¹ • ∫t in 0..T,T⁻¹ • ∫u in 0..T,shiftedCorrelation d ν μ t u

def averageCell(d:Data)(ν μ:ℝ)(p:Triple)(T:ℝ):ℂ:=
  weight d p*atomAverage (gap1 d p-ν) T*atomAverage (gap2 d p-μ) T

theorem actual_double_average(d:Data)(ν μ T:ℝ)(hT:0<T):
    doubleAverage d ν μ T=∑'p,averageCell d ν μ p T:=by
  have U(t:ℝ):T⁻¹ • (∫u in 0..T,shiftedCorrelation d ν μ t u)=
      ∑'p,(weight d p*atomAverage (gap2 d p-μ) T)*oscillation (gap1 d p-ν) t:=by
    simp_rw [literal_modulated]
    have W:Summable (fun p=>‖weight d p*oscillation (gap1 d p-ν) t‖):=by
      simpa only [norm_mul,oscillation_norm,mul_one] using actual_weight_abs_summable d
    have E:=actual_weighted_average (fun p=>weight d p*oscillation (gap1 d p-ν) t) W
      (fun p=>gap2 d p-μ) T hT.le
    change T⁻¹ • (∫u in 0..T,∑'p,modCell d ν μ p t u)=_ at E
    rw [E]
    apply tsum_congr
    intro p
    ring
  unfold doubleAverage
  simp_rw [U]
  have W:Summable (fun p=>‖weight d p*atomAverage (gap2 d p-μ) T‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun p=>by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (atomAverage_norm _ hT)) (actual_weight_abs_summable d)
  rw [actual_weighted_average _ W _ T hT.le]
  apply tsum_congr
  intro p
  unfold averageCell
  ring

#print axioms actual_weighted_average
#print axioms actual_double_average
end AdS5CFT4.SUSY.ThermalTriple
