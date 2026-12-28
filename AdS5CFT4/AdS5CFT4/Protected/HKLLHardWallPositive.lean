import AdS5CFT4.Protected.HKLLUVRadialNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The actual UV-normalizable radial mode has a strictly
positive finite norm in any finite hard-wall interval; the
selected solution is not assumed nonzero everywhere. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open Real Set Filter MeasureTheory
open scoped Topology
lemma interval_weight_L1(d:ℝ)(hd:3<d)(a b:FourierMode)(ε R:ℝ)(he:0≤ε)(hR:ε≤R):
    IntervalIntegrable (pairWeight d a b) volume ε R:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hR]
  exact (pair_continuous_UV d hd a b).mono fun z hz=>he.trans hz.1
lemma mode_positive_near_UV(d:ℝ)(hd:3<d)(a:FourierMode)(R:ℝ)(hR:0<R):
    ∃δ:ℝ,0<δ ∧ δ≤R ∧ ∀z∈Ioo 0 δ,0<realMode d a z:=by
  have H:∀ᶠ z in 𝓝 (0:ℝ), (1/2:ℝ)<amp d a z:=by
    apply (amp_cont d hd a).continuousAt.eventually
    rw [amp_zero d hd]
    exact lt_mem_nhds (by norm_num)
  obtain ⟨r,hr,h⟩:=Metric.eventually_nhds_iff.mp H
  refine ⟨min R (r/2),lt_min hR (half_pos hr),min_le_left _ _,?_⟩
  intro z hz
  have Rz:z<r:=lt_trans (lt_of_lt_of_le hz.2 (min_le_right _ _)) (by linarith)
  have E:(1/2:ℝ)<amp d a z:=h (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hz.1];exact Rz)
  rw [actual_amp]
  exact mul_pos (Real.rpow_pos_of_pos hz.1 _) (by linarith)
theorem true_radial_norm_positive(d:ℝ)(hd:3<d)(a:FourierMode)(R:ℝ)(hR:0<R):
    0<∫z in 0..R,pairWeight d a a z:=by
  obtain ⟨δ,hδ,hδR,H⟩:=mode_positive_near_UV d hd a R hR
  have I1:=interval_weight_L1 d hd a a 0 δ le_rfl hδ.le
  have I2:=interval_weight_L1 d hd a a δ R hδ.le hδR
  have P:0<∫z in 0..δ,pairWeight d a a z:=by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on I1 _ hδ
    intro z hz
    unfold pairWeight
    exact mul_pos (mul_pos (by have := hz.1;positivity) (H z hz)) (H z hz)
  have Q:0≤∫z in δ..R,pairWeight d a a z:=by
    apply intervalIntegral.integral_nonneg hδR
    intro z hz
    have Z:0<z:=hδ.trans_le hz.1
    unfold pairWeight
    rw [mul_assoc,←sq]
    positivity
  rw [←intervalIntegral.integral_add_adjacent_intervals I1 I2]
  linarith
theorem true_positive_frequency_UV_norm(L d:ℝ)(hL:0<L)(hd:3<d)(a:FourierMode)(hw:0<a.omega)(R:ℝ)(hR:0<R)(t:ℝ):
    (∫z in 0..R,modeDensity L d a z t)=2*a.omega*L^3*(∫z in 0..R,pairWeight d a a z)∧
    0<∫z in 0..R,modeDensity L d a z t:=by
  have E:(∫z in 0..R,modeDensity L d a z t)=2*a.omega*L^3*(∫z in 0..R,pairWeight d a a z):=by
    rw [←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_of_le hR.le,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    exact actual_KG_density L d hL hd a z t hz.1
  refine ⟨E,?_⟩
  rw [E]
  exact mul_pos (by positivity) (true_radial_norm_positive d hd a R hR)
#print axioms true_radial_norm_positive
#print axioms true_positive_frequency_UV_norm
end AdS5CFT4.Protected.HKLL
