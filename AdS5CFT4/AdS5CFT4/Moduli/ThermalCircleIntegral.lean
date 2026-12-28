import AdS5CFT4.Moduli.ThermalCircleDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual finite cutoff response as a regular double integral.
The radial integral is over the hemisphere chart, and the angular
integral is over the physical full polar circle, not a chosen ray. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalCircle
open Real Filter Set MeasureTheory
open scoped Interval Topology

def correctedRadial (time:Bool)(m R ε θ:ℝ):ℝ:=∫z in ε..R,corrected time m R z θ
def correctedArea (time:Bool)(m R ε:ℝ):ℝ:=∫θ in (0:ℝ)..2*Real.pi,correctedRadial time m R ε θ

theorem corrected_meas_z (time:Bool)(m R θ:ℝ):Measurable (fun z=>corrected time m R z θ):=by
  cases time <;>unfold corrected source radicand f <;>fun_prop

theorem corrected_cont_z (time:Bool){m R z:ℝ}(Rp:0<R)(fp:0<f m z)(θ:ℝ):
    ContinuousAt (fun y=>corrected time m R y θ) z:=by
  cases time <;>simp only [corrected,source,radicand,Bool.false_eq_true,ite_false,ite_true] <;>
    unfold f at fp ⊢ <;>fun_prop (disch := first | exact fp.ne' | positivity)

theorem corrected_cont_angle (time:Bool){m R z:ℝ}(Rp:0<R)(fp:0<f m z)(θ:ℝ):
    ContinuousAt (fun u=>corrected time m R z u) θ:=by
  cases time <;>simp only [corrected,source,radicand,Bool.false_eq_true,ite_false,ite_true] <;>
    fun_prop (disch := first | exact fp.ne' | positivity)

theorem corrected_cont_m (time:Bool){R:ℝ}(Rp:0<R)(z θ:ℝ):
    ContinuousAt (fun m=>corrected time m R z θ) 0:=by
  cases time <;>simp only [corrected,source,radicand,Bool.false_eq_true,ite_false,ite_true] <;>
    unfold f <;>fun_prop (disch := first | positivity | norm_num)

theorem corrected_radial_bound (time:Bool){m R ε:ℝ}(Rp:0<R)(mp:0≤m)(small:m*R^4≤1/2)
    (ep:0≤ε)(le:ε≤R)(θ:ℝ):
    ‖correctedRadial time m R ε θ‖≤3*R^4:=by
  unfold correctedRadial
  have D:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=ε) (b:=R)
    (C:=3*R^3) (f:=fun z=>corrected time m R z θ) (by
      intro z hz
      rw [uIoc_of_le le] at hz
      rw [Real.norm_eq_abs]
      exact corrected_bound time Rp mp small ⟨ep.trans hz.1.le,hz.2⟩ θ)
  rw [abs_of_nonneg (sub_nonneg.mpr le)] at D
  nlinarith [mul_nonneg (show 0≤3*R^3 by positivity) ep]

theorem radial_continuous_angle (time:Bool){m R ε:ℝ}(Rp:0<R)(mp:0≤m)(small:m*R^4≤1/2)
    (ep:0≤ε)(le:ε≤R):
    Continuous (correctedRadial time m R ε):=by
  apply continuous_iff_continuousAt.mpr
  intro θ
  unfold ContinuousAt correctedRadial
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>3*R^3)
  · exact Eventually.of_forall (fun θ=>(corrected_meas_z time m R θ).aestronglyMeasurable)
  · exact Eventually.of_forall (fun θ=>Eventually.of_forall (fun z hz=>by
      rw [uIoc_of_le le] at hz
      rw [Real.norm_eq_abs]
      exact corrected_bound time Rp mp small ⟨ep.trans hz.1.le,hz.2⟩ θ))
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun z hz=>by
      rw [uIoc_of_le le] at hz
      have fp:0<f m z:=lt_of_lt_of_le (by norm_num) (small_f Rp mp small ⟨ep.trans hz.1.le,hz.2⟩)
      exact (corrected_cont_angle time Rp fp θ).tendsto)

theorem radial_m_limit (time:Bool){R:ℝ}(Rp:0<R)(θ:ℝ):
    Tendsto (fun m=>correctedRadial time m R 0 θ) (𝓝[>]0) (𝓝 (correctedRadial time 0 R 0 θ)):=by
  have p:0<1/(2*R^4):=by positivity
  unfold correctedRadial
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>3*R^3)
  · exact Eventually.of_forall (fun m=>(corrected_meas_z time m R θ).aestronglyMeasurable)
  · filter_upwards [Ioo_mem_nhdsGT p] with m hm
    have small:m*R^4≤1/2:=by
      have H: m<1/(2*R^4):=hm.2
      have P:= (lt_div_iff₀ (by positivity:0<2*R^4)).mp H
      nlinarith
    exact Eventually.of_forall (fun z hz=>by
      rw [uIoc_of_le Rp.le] at hz
      rw [Real.norm_eq_abs]
      exact corrected_bound time Rp hm.1.le small ⟨hz.1.le,hz.2⟩ θ)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun z _=>(corrected_cont_m time Rp z θ).tendsto.mono_left nhdsWithin_le_nhds)

theorem area_m_limit (time:Bool){R:ℝ}(Rp:0<R):
    Tendsto (fun m=>correctedArea time m R 0) (𝓝[>]0) (𝓝 (correctedArea time 0 R 0)):=by
  have p:0<1/(2*R^4):=by positivity
  unfold correctedArea
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>3*R^4)
  · filter_upwards [Ioo_mem_nhdsGT p] with m hm
    have small:m*R^4≤1/2:=by
      have H:= (lt_div_iff₀ (by positivity:0<2*R^4)).mp hm.2
      nlinarith
    exact (radial_continuous_angle time Rp hm.1.le small le_rfl Rp.le).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT p] with m hm
    have small:m*R^4≤1/2:=by
      have H:= (lt_div_iff₀ (by positivity:0<2*R^4)).mp hm.2
      nlinarith
    exact Eventually.of_forall (fun θ _=>corrected_radial_bound time Rp hm.1.le small le_rfl Rp.le θ)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun θ _=>radial_m_limit time Rp θ)

#print axioms correctedRadial
#print axioms radial_m_limit
#print axioms area_m_limit
end AdS5CFT4.Moduli.ThermalCircle
