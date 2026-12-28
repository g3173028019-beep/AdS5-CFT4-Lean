import AdS5CFT4.Protected.RoundFiveHarmonicFischer
/-! Original sphere integral between a harmonic degree m test and
an arbitrary degree m+2 polynomial. The one additional real Wick
contraction corresponds precisely to an actual Laplacian of the
source; the coefficient is half the next harmonic scale. -/
noncomputable section
namespace AdS5CFT4.Protected.RoundFive.GeneralMoment
open KK.Polarization RoundFive MvPolynomial Finset
open scoped ComplexConjugate
open MeasureTheory Real MixedExchange AdS5CFT4.Perturbative.BargmannTransport
theorem raised_factor(m:ℕ):factor (m+1)*((m:ℂ)+1)*((2:ℂ)^m*(m.factorial:ℂ))=(harmonicScale (m+1):ℂ)/2:=by
 unfold factor harmonicScale
 push_cast
 rw [Nat.factorial_succ m,pow_succ (2:ℂ) m,pow_succ (4:ℂ) m]
 rw [show (4:ℂ)^m=((2:ℂ)^m)^2 by rw [←pow_mul,pow_mul'];norm_num]
 have A:(m.factorial:ℂ)≠0:=by positivity
 have B:((m+1+2).factorial:ℂ)≠0:=by positivity
 have H:(2:ℂ)^m≠0:=pow_ne_zero _ (by norm_num)
 have D:((m:ℂ)+1)≠0:=by exact_mod_cast (show m+1≠0 by omega)
 push_cast
 field_simp [A,B,H,D] <;>ring
theorem measured_raised(m:ℕ)(F G:P)(HF:F.IsHomogeneous m)(HG:G.IsHomogeneous (m+2))(L:lap F=0):
 (∫s:S,conj (eval (real6 s) F)*eval (real6 s) G ∂angular)=
 (harmonicScale (m+1):ℂ)/2*Gaussian.inner F (lap G):=by
 have H:(conjPoly F*G).IsHomogeneous (2*(m+1)):=by convert (conj_hom F m HF).mul HG using 1 <;>omega
 have A:=real_moment (m+1) (conjPoly F*G) H
 rw [sphereI_read,raised_contraction m F G HF HG L] at A
 simp only [map_mul,real_eval_conj] at A
 rw [A]
 linear_combination Gaussian.inner F (lap G)*raised_factor m
theorem raised_mirror(m:ℕ)(F G:P)(HF:F.IsHomogeneous m)(HG:G.IsHomogeneous (m+2))(L:lap F=0):
 (∫s:S,conj (eval (real6 s) G)*eval (real6 s) F ∂angular)=
 (harmonicScale (m+1):ℂ)/2*Gaussian.inner (lap G) F:=by
 have E:=congrArg conj (measured_raised m F G HF HG L)
 rw [←integral_conj,map_mul,inner_conj] at E
 have A:conj ((harmonicScale (m+1):ℂ)/2)=(harmonicScale (m+1):ℂ)/2:=by
   rw [←Complex.ofReal_ofNat,←Complex.ofReal_div,Complex.conj_ofReal]
 simp only [map_mul,Complex.conj_conj,A] at E
 simpa only [mul_comm] using E
end AdS5CFT4.Protected.RoundFive.GeneralMoment
#print axioms AdS5CFT4.Protected.RoundFive.GeneralMoment.measured_raised
#print axioms AdS5CFT4.Protected.RoundFive.GeneralMoment.raised_mirror
