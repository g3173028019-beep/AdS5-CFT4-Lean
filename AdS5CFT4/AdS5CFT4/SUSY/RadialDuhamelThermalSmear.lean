import AdS5CFT4.SUSY.RadialDuhamelCutoffDerivative
import AdS5CFT4.SUSY.ThermalLehmannRegular
/-! The weighted Hilbert--Schmidt input has a concrete thermal
meaning. At radial smearing σ=β/4, the actual square norm of
the two-sided smeared marginal operator is Z times the
previously checked positive thermal midpoint measure. Its
summability follows from the true finite reference thermal
trace input, not from arbitrary unsmeared operator boundedness.
This binds the regulated countable marginal cutoff to an
independently measured physical source condition. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open Real Complex Filter ThermalLehmann
open scoped Topology

def thermalSource(d:Data)(i j:ℕ):ℂ:=d.matrixElement (i,j)

lemma actual_thermal_source_hermitian(d:Data)(i j:ℕ):
    star (thermalSource d i j)=thermalSource d j i:=by
  unfold thermalSource
  have Q:=d.hermitian (j,i)
  simpa [Complex.star_def] using Q.symm

theorem actual_thermal_smear_weight(d:Data)(p:ℕ×ℕ):
    Complex.normSq (smearSource d.energy (d.beta/4) (thermalSource d) p.1 p.2)=
      partition d*midWeight d p:=by
  rw [actual_smeared_source_read,Complex.normSq_mul,Complex.normSq_ofReal,midWeight_actual]
  unfold thermalSource strength
  rw [←Complex.normSq_eq_norm_sq,←Real.exp_add,
    show -(d.beta/4)*(d.energy p.1+d.energy p.2)+
      -(d.beta/4)*(d.energy p.1+d.energy p.2)= -d.beta*(d.energy p.1+d.energy p.2)/2 by ring]
  field_simp [(partition_pos d).ne']

theorem actual_thermal_smear_summable(d:Data):
    Summable (fun p:ℕ×ℕ=>Complex.normSq (smearSource d.energy (d.beta/4) (thermalSource d) p.1 p.2)):=by
  simp_rw [actual_thermal_smear_weight]
  exact (actual_midWeight_summable d).mul_left _

theorem actual_midpoint_regulated_cut_derivative(d:Data)(u v:ℕ→ℂ)(τ:ℝ)(hτ:0≤τ)
    (SU:Summable (fun i=>Complex.normSq (u i)))
    (SV:Summable (fun i=>Complex.normSq (v i))):
    Tendsto (fun s:Finset ℕ=>deriv (cutPhysicalTransfer s d.energy (thermalSource d) u v (d.beta/4) τ 0) 0)
      atTop (𝓝 (∑'p:ℕ×ℕ,smearedPair d.energy (thermalSource d) u v (d.beta/4) τ p)):=
  actual_cut_derivative_limit d.energy (thermalSource d) u v _ τ 0 hτ d.nonnegative SU SV
    (actual_thermal_smear_summable d)

#print axioms actual_thermal_smear_weight
#print axioms actual_midpoint_regulated_cut_derivative
end AdS5CFT4.SUSY.RadialDuhamel
