import AdS5CFT4.SUSY.DOParameterSeries
import AdS5CFT4.SUSY.DolanOsborn
/-! True derivative of the existing DO seed including its
principal complex power, for real exchanged weight in the
regular positive chamber. The explicit log contribution
is retained separately from the differentiated Gauss series. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Complex Blocks

theorem actual_cpow_weight_derivative(z:ℂ)(Z:z≠0)(h:ℝ):
    HasDerivAt (fun t:ℝ=>z^(t:ℂ)) (z^(h:ℂ)*Complex.log z) h:=by
  have J:=(((hasDerivAt_id h).ofReal_comp).const_mul (Complex.log z)).cexp
  simp_rw [Complex.cpow_def_of_ne_zero Z]
  simpa only [Complex.ofReal_one,mul_one,id_eq] using J

def seedParameterDerivative(h s:ℝ)(z:ℂ):ℂ:=
  z^(h:ℂ)*(Complex.log z*(gauss (h+s:ℝ) (h+s:ℝ) (2*(h:ℂ))).sum z+
    gaussParameterDerivative h s z)

theorem actual_seed_parameter_derivative(h s:ℝ)(hh:0<h)(hs:0≤s){z:ℂ}
    (Z0:z≠0)(Z:‖z‖<1):
    HasDerivAt (fun t:ℝ=>seed s s (t:ℂ) z) (seedParameterDerivative h s z) h:=by
  have A:=actual_cpow_weight_derivative z Z0 h
  have B:=actual_gauss_parameter_derivative h s hh hs Z
  convert A.mul B using 1
  · funext t
    simp [seed,Complex.ofReal_add]
  · unfold seedParameterDerivative
    ring

#print axioms actual_seed_parameter_derivative
end AdS5CFT4.SUSY.MarginalSpin
