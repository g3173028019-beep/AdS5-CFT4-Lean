import AdS5CFT4.Perturbative.ThermalScalarGroundBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Strict first strong-coupling confinement correction from the curved form

Set q=1/l_s and a(q)=the actual variational onset in k=β/(2π l_s²).
The previous full curved radial form sandwich implies
a(q)-√2 q→-2, despite not assuming a Gaussian eigenstate in the
curved space. Therefore the actual temperature readout
q²/(2π a(q)) - q/(2√2π) tends to 1/(2π).
This is within the specified leading thermal scalar effective action.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalScalar
open Real Filter Set
open scoped Topology

def kAt (q : ℝ) := threshold (1/q)
def strongTemperature (q : ℝ) := q^2/(2*π*kAt q)
def c : ℝ := sqrt 2
theorem c_pos : 0<c := sqrt_pos.mpr (by norm_num)
theorem c_sq : c^2=2 := sq_sqrt (by norm_num)

theorem inverse_small {q : ℝ} (hq : 2<q) : 0<1/q ∧ 1/q<1/2 := by
  have qp : 0<q := by linarith
  exact ⟨one_div_pos.mpr qp,(div_lt_div_iff₀ qp (by norm_num : (0:ℝ)<2)).mpr (by linarith)⟩

theorem upper_offset {q : ℝ} (hq : 2<q) :
    upperRoot (1/q)-c*q = -2+4/(sqrt (4+2*q^2)+c*q) := by
  have qp : 0<q := by linarith
  unfold upperRoot
  rw [show 2/(1/q)^2=2*q^2 by field_simp [qp.ne']]
  have A : (sqrt (4+2*q^2))^2=4+2*q^2 := sq_sqrt (by positivity)
  have B : (c*q)^2=2*q^2 := by rw [mul_pow,c_sq]
  have N : sqrt (4+2*q^2)+c*q≠0 := by positivity [c_pos]
  have H : sqrt (4+2*q^2)-c*q=4/(sqrt (4+2*q^2)+c*q) := by
    apply (eq_div_iff N).mpr
    nlinarith only [A,B]
  linarith only [H]

theorem lower_offset {q : ℝ} (hq : 2<q) :
    lowerRoot (1/q)-c*q = -2-2/(sqrt (2*q^2-2)+c*q) := by
  have qp : 0<q := by linarith
  unfold lowerRoot
  rw [show 2/(1/q)^2=2*q^2 by field_simp [qp.ne']]
  have A : (sqrt (2*q^2-2))^2=2*q^2-2 := sq_sqrt (by nlinarith only [hq,sq_nonneg (q-2)])
  have B : (c*q)^2=2*q^2 := by rw [mul_pow,c_sq]
  have N : sqrt (2*q^2-2)+c*q≠0 := by positivity [c_pos]
  have H : sqrt (2*q^2-2)-c*q= -2/(sqrt (2*q^2-2)+c*q) := by
    apply (eq_div_iff N).mpr
    nlinarith only [A,B]
  rw [show sqrt (2*q^2-2)-2-c*q=(sqrt (2*q^2-2)-c*q)-2 by ring,H]
  ring

private theorem denominator_atTop (a : ℝ) :
    Tendsto (fun q:ℝ=>sqrt (a+2*q^2)+c*q) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun q:ℝ=>c*q)
  · intro q
    exact le_add_of_nonneg_left (sqrt_nonneg _)
  · exact (tendsto_const_mul_atTop_of_pos c_pos).mpr tendsto_id

theorem upper_limit :
    Tendsto (fun q:ℝ=>upperRoot (1/q)-c*q) atTop (𝓝 (-2)) := by
  have E : Tendsto (fun q:ℝ=>4/(sqrt (4+2*q^2)+c*q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (denominator_atTop 4)
  have T := E.const_add (-2)
  rw [add_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with q hq
  exact (upper_offset hq).symm

theorem lower_limit :
    Tendsto (fun q:ℝ=>lowerRoot (1/q)-c*q) atTop (𝓝 (-2)) := by
  have E : Tendsto (fun q:ℝ=>2/(sqrt (-2+2*q^2)+c*q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (denominator_atTop (-2))
  have T := E.neg.const_add (-2)
  have T0 : Tendsto (fun q:ℝ=>-2-2/(sqrt (-2+2*q^2)+c*q)) atTop (𝓝 (-2:ℝ)) := by
    simpa only [neg_zero,add_zero,sub_eq_add_neg] using T
  apply T0.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with q hq
  rw [lower_offset hq,show -2+2*q^2=2*q^2-2 by ring]

theorem actual_k_offset : Tendsto (fun q:ℝ=>kAt q-c*q) atTop (𝓝 (-2)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower_limit upper_limit
  · filter_upwards [eventually_gt_atTop (2:ℝ)] with q hq
    exact sub_le_sub_right (threshold_bounds (inverse_small hq).1 (inverse_small hq).2).1 _
  · filter_upwards [eventually_gt_atTop (2:ℝ)] with q hq
    exact sub_le_sub_right (threshold_bounds (inverse_small hq).1 (inverse_small hq).2).2 _

theorem actual_k_scaled : Tendsto (fun q:ℝ=>kAt q/q) atTop (𝓝 c) := by
  have H := actual_k_offset.div_atTop tendsto_id
  have I := H.const_add c
  rw [add_zero] at I
  apply I.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with q hq
  have qp : 0<q := by linarith
  simp only [id]
  field_simp [qp.ne'] <;>ring

theorem actual_strong_temperature :
    Tendsto (fun q:ℝ=>strongTemperature q-q/(2*π*c)) atTop (𝓝 (1/(2*π))) := by
  have P := actual_k_offset.neg.div (actual_k_scaled.const_mul (2*π*c)) (by positivity [c_pos])
  have E : -(-2:ℝ)/(2*π*c*c)=1/(2*π) := by rw [show 2*π*c*c=2*π*c^2 by ring,c_sq];ring
  rw [E] at P
  apply P.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with q hq
  have qp : 0<q := by linarith
  have K : 0<kAt q := threshold_pos (inverse_small hq).1 (inverse_small hq).2
  change -(kAt q-c*q)/(2*π*c*(kAt q/q))=strongTemperature q-q/(2*π*c)
  unfold strongTemperature
  field_simp [qp.ne',K.ne',pi_ne_zero,c_pos.ne'] <;>ring

#print axioms actual_k_offset
#print axioms actual_strong_temperature
end AdS5CFT4.Perturbative.ThermalScalar
