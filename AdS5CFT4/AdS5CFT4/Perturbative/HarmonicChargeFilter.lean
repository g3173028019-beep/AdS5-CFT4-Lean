import AdS5CFT4.Perturbative.HarmonicFullAction
import AdS5CFT4.Perturbative.HarmonicCutSupercharge
import AdS5CFT4.Perturbative.CircularSUFrame
/-! # Exact compact little-group projection in the restored physical harmonic cut
The two phases are integrated on their actual full period and select precisely
the two individual central-charge-zero site constraints. This connects the
measured exterior rotation and angular integral to physical singleton words. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HarmonicCut
open Complex Real MagnonRep CircularCurve
open scoped Interval
set_option backward.isDefEq.respectTransparency false
def phaseAverage (k:ℤ):ℂ:=(∫t in (0:ℝ)..2*π,phase ((k:ℝ)*t))/((2*π:ℝ):ℂ)
theorem compact_filter (k:ℤ):phaseAverage k=if k=0 then 1 else 0:=by
  by_cases K:k=0
  · subst k;unfold phaseAverage;norm_num [phase,smul_eq_mul] <;>field_simp [Real.pi_ne_zero]
  · have N:(I*(k:ℂ))≠0:=mul_ne_zero I_ne_zero (by exact_mod_cast K)
    have D (x:ℝ):HasDerivAt (fun t=>phase ((k:ℝ)*t)/(I*(k:ℂ))) (phase ((k:ℝ)*x)) x:=by
      convert (phase_deriv (k:ℝ) x).div_const (I*(k:ℂ)) using 1
      push_cast;field_simp [N]
    have E:Continuous (fun t:ℝ=>phase ((k:ℝ)*t)):=by unfold phase;fun_prop
    have W:phase ((k:ℝ)*(2*π))=1:=by simpa [phase,mul_assoc] using Complex.exp_int_mul_two_pi_mul_I k
    unfold phaseAverage
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>D x) (E.intervalIntegrable _ _),W,show phase ((k:ℝ)*0)=1 by simp [phase] ]
    simp [K]
def projectedPhase (w:List Leg):ℂ:=phaseAverage (siteCharge false w-2)*phaseAverage (siteCharge true w-2)
theorem actual_charge_filter (w:List Leg):projectedPhase w=if siteCharge false w=2 ∧ siteCharge true w=2 then 1 else 0:=by
  classical
  unfold projectedPhase
  rw [compact_filter,compact_filter]
  by_cases X:siteCharge false w=2 <;>by_cases Y:siteCharge true w=2 <;>simp [sub_eq_zero,X,Y]
end AdS5CFT4.Perturbative.HarmonicCut
#print axioms AdS5CFT4.Perturbative.HarmonicCut.actual_charge_filter
