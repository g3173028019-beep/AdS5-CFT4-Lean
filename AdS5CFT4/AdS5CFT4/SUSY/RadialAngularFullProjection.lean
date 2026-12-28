import AdS5CFT4.SUSY.RadialAngularCells
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual normalized Gegenbauer projection may pass
through the *full* angular-radial block sum, not merely a
finite list of polynomials. Uniform absolute angle control
gives summable L¹ norms on the true finite polar interval. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialAngular
open Real MeasureTheory Filter Set
open scoped Topology Interval Classical

abbrev polarMeasure:Measure ℝ:=volume.restrict (Ioc 0 π)

def spinRead {ι:Type*}(d:ι→AngularDatum)(r:ℝ)(j:ℕ):ℝ:=
  ∑'p:AngularCell ι,if p.2=j then angCell d r p else 0

def projectionTerm {ι:Type*}(d:ι→AngularDatum)(r:ℝ)(j:ℕ)(p:AngularCell ι)(θ:ℝ):ℝ:=
  angCell d r p*(angular p.2 θ*projectionKernel j θ)

lemma projectionTerm_cont {ι:Type*}(d:ι→AngularDatum)(r:ℝ)(j:ℕ)(p:AngularCell ι):
    Continuous (projectionTerm d r j p):=
  continuous_const.mul ((angular_cont _).mul (kernel_cont _))

lemma projectionTerm_bound {ι:Type*}(d:ι→AngularDatum){r:ℝ}(hr:0≤r)(j:ℕ)(p:AngularCell ι)(θ:ℝ):
    ‖projectionTerm d r j p θ‖≤angCell d r p*((2/π)*(j+1:ℝ)^2):=by
  unfold projectionTerm
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (angCell_nonneg d hr p)]
  apply mul_le_mul_of_nonneg_left _ (angCell_nonneg d hr p)
  calc
    _≤1*‖projectionKernel j θ‖:=mul_le_mul_of_nonneg_right (actual_angular_bound _ _) (norm_nonneg _)
    _≤_:=by rw [one_mul];exact kernel_bound _ _

lemma actual_projection_integral_major {ι:Type*}(d:ι→AngularDatum){r:ℝ}(hr:0≤r)(j:ℕ)(p:AngularCell ι):
    (∫ θ,‖projectionTerm d r j p θ‖ ∂polarMeasure)≤
      π*(angCell d r p*((2/π)*(j+1:ℝ)^2)):=by
  have C:=intervalIntegral.integral_mono_on pi_pos.le
    ((projectionTerm_cont d r j p).norm.intervalIntegrable (μ:=volume) 0 π)
    (intervalIntegrable_const (μ:=volume) (c:=angCell d r p*((2/π)*(j+1:ℝ)^2)))
    (fun θ _=>projectionTerm_bound d hr j p θ)
  rw [intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_const] at C
  simpa [polarMeasure,smul_eq_mul] using C

theorem actual_angular_full_projection {ι:Type*}[Countable ι]
    (d:ι→AngularDatum){r:ℝ}(hr:0≤r)(j:ℕ)(R:Summable (angCell d r)):
    (∫ θ in (0:ℝ)..π,angularLong d r θ*projectionKernel j θ)=spinRead d r j:=by
  have H(p:AngularCell ι):Integrable (projectionTerm d r j p) polarMeasure:=
    ((projectionTerm_cont d r j p).intervalIntegrable 0 π).1
  have S:Summable (fun p:AngularCell ι=>∫ θ,‖projectionTerm d r j p θ‖ ∂polarMeasure):=by
    apply Summable.of_nonneg_of_le (fun p=>integral_nonneg (fun _=>norm_nonneg _))
      (actual_projection_integral_major d hr j)
      ((R.mul_right ((2/π)*(j+1:ℝ)^2)).mul_left π)
  rw [intervalIntegral.integral_of_le pi_pos.le]
  change (∫θ,angularLong d r θ*projectionKernel j θ ∂polarMeasure)=_
  calc
    _=∫θ,(∑'p:AngularCell ι,projectionTerm d r j p θ) ∂polarMeasure:=by
      apply integral_congr_ae
      filter_upwards with θ
      unfold angularLong projectionTerm
      rw [←tsum_mul_right]
      apply tsum_congr
      intro p
      ring
    _=∑'p:AngularCell ι,∫θ,projectionTerm d r j p θ ∂polarMeasure:=
      (integral_tsum_of_summable_integral_norm H S).symm
    _=spinRead d r j:=by
      unfold spinRead
      apply tsum_congr
      intro p
      unfold projectionTerm polarMeasure
      rw [←intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_const_mul,
        actual_angular_projection j p.2]
      by_cases E:p.2=j
      · simp [E]
      · simp [E,Ne.symm E]

#print axioms actual_projection_integral_major
#print axioms actual_angular_full_projection
end AdS5CFT4.SUSY.RadialAngular
