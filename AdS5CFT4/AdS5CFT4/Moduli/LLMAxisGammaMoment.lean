import AdS5CFT4.Moduli.LLMAxisRadialGram
/-! True squared-radius marginal of a single initially occupied
Bargmann monomial, evaluated in the original normalized Gaussian
measure. All real radial test integrals are genuine Lebesgue
integrals, with no law of independent points assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Ginibre MeasureTheory Finset Complex Real Set
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure
open AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments
open scoped ComplexConjugate BigOperators

def gammaWeight(k:ℕ)(s:ℝ):ℝ:=s^k*Real.exp (-s)/(k.factorial:ℝ)
def gammaMoment(k:ℕ)(f:ℝ→ℝ):ℝ:=∫s in Ioi (0:ℝ),f s*gammaWeight k s
def radialReal(f:ℝ→ℝ):ℂ→ℂ:=radialTest (fun s=>(f s:ℂ))

theorem radial_gamma_change(k:ℕ)(f:ℝ→ℝ):
 (∫z:ℂ,f (‖z‖^2)*AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments.radial (2*k) z)=
  π*(∫s in Ioi (0:ℝ),f s*s^k*Real.exp (-s)):=by
 let g:ℝ→ℝ:=fun s=>f s*s^k*Real.exp (-s)
 have E:=integral_comp_rpow_Ioi g (p:=2) (by norm_num)
 -- Rewrite the actual square-radius substitution as the polar radial moment.
 have H:(∫x in Ioi (0:ℝ), (2*x)*g (x^2))=
    2*∫x in Ioi (0:ℝ),x*(f (x^2)*x^(2*k)*Real.exp (-(x^2))) :=by
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [g,pow_mul,mul_assoc]
 have J: (∫x in Ioi (0:ℝ), (2*x)*g (x^2))=∫s in Ioi (0:ℝ),g s:=by
  simpa only [smul_eq_mul,Real.rpow_two,show (2:ℝ)-1=1 by norm_num,Real.rpow_one,abs_of_pos (by norm_num:0<(2:ℝ))] using E
 rw [H] at J
 have R:(∫z:ℂ,f (‖z‖^2)*AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments.radial (2*k) z)=
   2*π*(∫x in Ioi (0:ℝ),x*(f (x^2)*x^(2*k)*Real.exp (-(x^2)))):=by
  rw [show (fun z:ℂ=>f (‖z‖^2)*AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments.radial (2*k) z)=
    (fun z:ℂ=>f (‖z‖^2)*‖z‖^(2*k)*Real.exp (-(‖z‖^2))) by
     funext z;unfold AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments.radial;ring,
     planar_radial (fun x=>f (x^2)*x^(2*k)*Real.exp (-(x^2)))]
 rw [R]
 nlinarith only [congrArg (fun x:ℝ=>π*x) J]

theorem actual_gamma_diagonal {N:ℕ}(u:Fin N→ℕ)(f:ℝ→ℝ)(a:Fin N):
 gram u (radialReal f) a a=(gammaMoment (u a) f:ℂ):=by
 rw [radialReal,true_radial_gram]
 simp_rw [diagonal_pointwise,radialTest,←Complex.ofReal_mul]
 rw [integral_complex_ofReal,radial_gamma_change]
 unfold gammaMoment gammaWeight
 have H:(∫s in Ioi (0:ℝ),f s*(s^(u a)*Real.exp (-s)/(u a).factorial))=
    (∫s in Ioi (0:ℝ),f s*s^(u a)*Real.exp (-s))/(u a).factorial:=by
  rw [←integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  ring
 rw [H]
 push_cast
 have Q:((u a).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (u a)
 field_simp [Q,show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero]
 <;>ring

#print axioms radial_gamma_change
#print axioms actual_gamma_diagonal
end AdS5CFT4.Moduli.LLM.Probe
