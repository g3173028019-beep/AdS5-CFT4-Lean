import AdS5CFT4.Perturbative.CoulombForwardMomentClosure
import AdS5CFT4.Perturbative.CoulombMassiveMoments

/-! Exact bridge between the independent absorptive-cut primitive
and the literal real three-parameter Feynman measure. No merely
matching invented closed forms; reuse the actual simplex integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombForward
open MeasureTheory Set
open CoulombMassive

theorem actual_spectral_simplex {M:ℝ}(P:0<M)(n:ℕ):
    (∫s in Ioi (4*M),spectralDensity M n s)=
    ((n:ℝ)+1)/M^(n+2)*(∫ z,weight z*(U z)^n ∂cubeMeasure):=by
  have E:(∫ z,weight z*(U z)^n ∂cubeMeasure)=
    (n.factorial:ℝ)^2/(2*n+3).factorial:=by
    simpa only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,one_pow,mul_zero,add_zero] using cube_moment n 0
  rw [full_spectral_matches_coefficient P n,E]
  unfold forwardBoxCoefficient
  ring

#print axioms actual_spectral_simplex
end AdS5CFT4.Perturbative.CoulombForward
