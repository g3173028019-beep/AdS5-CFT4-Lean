import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exterior-circle resolvent geometric mean for actual BDS
uniformization. It is the integral over the genuine circle angle,
every nonzero Fourier mode cancels, and convergence is absolute. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BDSBare
open Real Complex MeasureTheory Set Filter
open scoped Topology Interval
abbrev circleMeasure:Measure ℝ:=volume.restrict (Ioc (0:ℝ) (2*π))
def winding(m:ℤ)(θ:ℝ):ℂ:=Complex.exp ((m:ℂ)*I*(θ:ℂ))
def circleMean(f:ℝ→ℂ):ℂ:=(2*(π:ℂ))⁻¹*∫θ,f θ ∂circleMeasure

theorem winding_norm(m:ℤ)(θ:ℝ):‖winding m θ‖=1:=by
  unfold winding
  rw [show (m:ℂ)*I*(θ:ℂ)=((m:ℝ)*θ:ℝ)*I by push_cast;ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem winding_integral(m:ℤ)(M:m≠0):
    (∫θ,winding m θ ∂circleMeasure)=0:=by
  rw [←intervalIntegral.integral_of_le (by positivity:0≤2*π)]
  unfold winding
  have N:(m:ℂ)*I≠0:=mul_ne_zero (by exact_mod_cast M) Complex.I_ne_zero
  rw [integral_exp_mul_complex N]
  have E:Complex.exp ((m:ℂ)*I*((2*π:ℝ):ℂ))=1:=by
    rw [show (m:ℂ)*I*((2*π:ℝ):ℂ)=(m:ℤ)*(2*π*I) by push_cast;ring,
      Complex.exp_intCast_mul]
    simp [Complex.exp_two_pi_mul_I]
  rw [E];simp

def geomMode(r:ℂ)(m:ℤ)(n:ℕ)(θ:ℝ):ℂ:=r^n*winding (m*(n:ℤ)) θ

theorem geom_mode_norm(r:ℂ)(m:ℤ)(n:ℕ)(θ:ℝ):‖geomMode r m n θ‖=‖r‖^n:=by
  rw [geomMode,norm_mul,norm_pow,winding_norm,mul_one]

theorem geom_mode_integrable(r:ℂ)(m:ℤ)(n:ℕ):Integrable (geomMode r m n) circleMeasure:=by
  have C:Continuous (geomMode r m n):=by unfold geomMode winding;fun_prop
  exact ((C.intervalIntegrable 0 (2*π)).1)

theorem geom_sum {r:ℂ}(R:‖r‖<1)(m:ℤ)(θ:ℝ):
    HasSum (fun n=>geomMode r m n θ) (1-r*winding m θ)⁻¹:=by
  have Q:‖r*winding m θ‖<1:=by rwa [norm_mul,winding_norm,mul_one]
  convert hasSum_geometric_of_norm_lt_one Q using 1
  funext n
  unfold geomMode winding
  rw [mul_pow,←Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem circle_geometric_average {r:ℂ}(R:‖r‖<1){m:ℤ}(M:m≠0):
    circleMean (fun θ=>(1-r*winding m θ)⁻¹)=1:=by
  have S:Summable (fun n:ℕ=>∫θ,‖geomMode r m n θ‖ ∂circleMeasure):=by
    simp_rw [geom_mode_norm,integral_const]
    have T: (circleMeasure Set.univ).toReal=2*π:=by
      simp [circleMeasure,Measure.restrict_apply,Real.volume_Ioc,pi_pos.le,max_eq_left (by positivity:0≤2*π)]
    change Summable (fun n:ℕ=>(circleMeasure Set.univ).toReal • ‖r‖^n)
    rw [T]
    simpa [smul_eq_mul] using (summable_geometric_of_lt_one (norm_nonneg r) R).mul_left (2*π)
  have H:=hasSum_integral_of_summable_integral_norm (geom_mode_integrable r m) S
  have F:(∫θ,(∑' n,geomMode r m n θ) ∂circleMeasure)=
    ∫θ,(1-r*winding m θ)⁻¹ ∂circleMeasure:=by
    apply integral_congr_ae; exact ae_of_all _ (fun θ=>(geom_sum R m θ).tsum_eq)
  rw [F] at H
  have E:(fun n:ℕ=>∫θ,geomMode r m n θ ∂circleMeasure)=fun n=>if n=0 then (2*(π:ℂ)) else 0:=by
    funext n
    by_cases N:n=0
    · subst n; simp [geomMode,winding,integral_const,Measure.restrict_apply,Real.volume_Ioc,
        ENNReal.toReal_ofReal (by positivity:0≤2*π),smul_eq_mul,max_eq_left (by positivity:0≤2*π)]
    · rw [if_neg N]
      simp only [geomMode,integral_const_mul]
      rw [winding_integral _ (mul_ne_zero M (by exact_mod_cast N)),mul_zero]
  have J:=H.tsum_eq
  rw [E,tsum_ite_eq] at J
  unfold circleMean
  rw [←J]
  exact inv_mul_cancel₀ (by positivity)

#print axioms circle_geometric_average
end AdS5CFT4.Perturbative.BDSBare
