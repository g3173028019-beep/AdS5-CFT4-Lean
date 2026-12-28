import AdS5CFT4.Localization.InternalCuspPhysicalQuartic
import AdS5CFT4.Localization.WallMixedSincCurvature
/-! Strong side curvature readout in the actual sin²θ, sin⁴θ
convention of 2203.09556 (2.10), not the naive θ⁴ coefficient.
The source's large-g identification of the classical F1 action
with the leading physical cusp remains an independent physics input. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.InternalCusp

lemma measured_angle_near_punct:
    Tendsto angle (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℝ)):=by
  apply tendsto_inf.2
  refine ⟨angle_tends_zero,tendsto_principal.2 ?_⟩
  filter_upwards [near_small_right] with ℓ H
  exact (angle_positive H.1 H.2).ne'

lemma measured_sinc_limit:Tendsto (fun ℓ:ℝ=>sinc (angle ℓ)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have S:=(continuous_sinc.continuousAt (x:=0)).tendsto.comp angle_tends_zero
  change Tendsto (fun ℓ=>sinc (angle ℓ)) (𝓝[>] (0:ℝ)) (𝓝 (sinc 0)) at S
  rw [sinc_zero] at S
  exact S

lemma actual_sin_deficit:
    Tendsto (fun ℓ:ℝ=>((angle ℓ)^2-(sin (angle ℓ))^2)/(angle ℓ)^4)
      (𝓝[>] (0:ℝ)) (𝓝 (1/3)):=by
  have H:=(AdS5CFT4.Localization.WallMixed.scaled_deficit_limit 1).comp measured_angle_near_punct
  have J:Tendsto (fun ℓ:ℝ=>(1-sinc (angle ℓ))/(angle ℓ)^2) (𝓝[>] (0:ℝ)) (𝓝 (1/6)):=by
    change Tendsto (fun ℓ=>(1-sinc (1*angle ℓ))/(angle ℓ)^2) (𝓝[>] (0:ℝ)) (𝓝 ((1:ℝ)^2/6)) at H
    simpa only [one_mul,one_pow] using H
  have S: Tendsto (fun ℓ:ℝ=>1+sinc (angle ℓ)) (𝓝[>] (0:ℝ)) (𝓝 2):=by
    convert tendsto_const_nhds.add measured_sinc_limit using 1 <;>norm_num
  have L:=J.mul S
  rw [show (1:ℝ)/6*2=1/3 by norm_num] at L
  apply L.congr'
  filter_upwards [near_small_right] with ℓ Hℓ
  have A:angle ℓ≠0:=(angle_positive Hℓ.1 Hℓ.2).ne'
  rw [sinc_of_ne_zero A]
  field_simp [A]
  ring

def classicalCurvatureRead(ℓ:ℝ):ℝ:=
    4*((2*reducedEnergy ℓ-(sin (angle ℓ))^2/π)/(sin (angle ℓ))^4)-1/π

theorem actual_classical_curvature:
    Tendsto classicalCurvatureRead (𝓝[>] (0:ℝ)) (𝓝 ((2*π^2-3)/(6*π^3))):=by
  have R:=actual_quartic_angle.const_mul (2:ℝ)
  have S:=actual_sin_deficit.const_mul (1/π)
  have W:=(R.add S).div (measured_sinc_limit.pow 4) (by norm_num : (1:ℝ)^4≠0)
  have J: Tendsto (fun ℓ:ℝ=>(2*reducedEnergy ℓ-(sin (angle ℓ))^2/π)/(sin (angle ℓ))^4)
      (𝓝[>] (0:ℝ)) (𝓝 ((2*(-1/(16*π^3))+(1/π)*(1/3))/(1:ℝ)^4)):=by
    apply W.congr'
    filter_upwards [near_small_right] with ℓ H
    have A:angle ℓ≠0:=(angle_positive H.1 H.2).ne'
    change (2*((reducedEnergy ℓ-(angle ℓ)^2/(2*π))/(angle ℓ)^4)+(1/π)*(((angle ℓ)^2-(sin (angle ℓ))^2)/(angle ℓ)^4))/(sinc (angle ℓ))^4 = _
    rw [sinc_of_ne_zero A]
    by_cases B:sin (angle ℓ)=0
    · simp [B,A]
    · field_simp [A,B,pi_ne_zero]
      ring
  have K:=(J.const_mul (4:ℝ)).sub_const (1/π)
  have E:4*((2*(-1/(16*π^3))+(1/π)*(1/3))/(1:ℝ)^4)-1/π=(2*π^2-3)/(6*π^3):=by
    field_simp [pi_ne_zero]
    ring
  rw [E] at K
  exact K

#print axioms actual_sin_deficit
#print axioms actual_classical_curvature
end AdS5CFT4.Localization.InternalCusp
