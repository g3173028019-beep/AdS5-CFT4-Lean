import AdS5CFT4.Localization.JointHermiteTripleRows
import AdS5CFT4.Localization.JointHermitePositive
import AdS5CFT4.Localization.MassWilsonCenter
/-! True joint integrability of the Wilson/Barnes tests under the
finite Hermite measures. The gap growth is bounded by a quadratic
polynomial, while every independent Gaussian orbital exponential
has its actual shifted polynomial integral. -/
noncomputable section
open MeasureTheory ProbabilityTheory Finset Real Polynomial
namespace AdS5CFT4.Localization.MassWilson
open JointHermite JointHermite3
open MassKernel

def tiltedOrb{N:ℕ}(a b:Fin N)(t:ℝ)(x:ℝ):ℝ:=orbitalPair a b x*exp (t*x)

theorem tilted_orb_int{N:ℕ}(a b:Fin N)(d:ℕ)(t:ℝ):
    Integrable (fun x:ℝ↦x^d*tiltedOrb a b t x) stdGaussian:=by
  have H:=integrable_gaussianPoly (X^d*orbitalPoly a b) t
  simpa [orbitalPoly_eval,Polynomial.eval_mul,gaussianPoly,tiltedOrb,mul_assoc] using H

theorem tilted_orb_zero_int{N:ℕ}(a b:Fin N)(t:ℝ):Integrable (tiltedOrb a b t) stdGaussian:=by
  simpa using tilted_orb_int a b 0 t

theorem gap_tilt_admissible(N:ℕ)(g:ℝ→ℝ)(M:Measurable g)(t u:ℝ){C:ℝ}(C0:0≤C)
    (D:∀z,|g z|≤C*(1+z^2)):
    jointAdmissible N (fun p↦g (p.1-p.2)*exp (t*p.1)*exp (u*p.2)):=by
  intro a b c d
  let A:=tiltedOrb a b t
  let B:=tiltedOrb c d u
  have J0:Integrable (fun p:ℝ×ℝ↦‖A p.1‖*‖B p.2‖) (stdGaussian.prod stdGaussian):=
    (tilted_orb_zero_int a b t).norm.mul_prod (tilted_orb_zero_int c d u).norm
  have J1:Integrable (fun p:ℝ×ℝ↦‖p.1^2*A p.1‖*‖B p.2‖) (stdGaussian.prod stdGaussian):=
    (tilted_orb_int a b 2 t).norm.mul_prod (tilted_orb_zero_int c d u).norm
  have J2:Integrable (fun p:ℝ×ℝ↦‖A p.1‖*‖p.2^2*B p.2‖) (stdGaussian.prod stdGaussian):=
    (tilted_orb_zero_int a b t).norm.mul_prod (tilted_orb_int c d 2 u).norm
  have H:Integrable (fun p:ℝ×ℝ↦g (p.1-p.2)*A p.1*B p.2) (stdGaussian.prod stdGaussian):=by
    apply ((J0.add ((J1.add J2).const_mul 2)).const_mul C).mono' (by
      have F:Continuous A:=by unfold A tiltedOrb orbitalPair WilsonMultiplicative.hfun;fun_prop
      have G:Continuous B:=by unfold B tiltedOrb orbitalPair WilsonMultiplicative.hfun;fun_prop
      exact (((M.comp (measurable_fst.sub measurable_snd)).mul (F.measurable.comp measurable_fst)).mul
        (G.measurable.comp measurable_snd)).aestronglyMeasurable)
    filter_upwards with p
    have H: (p.1-p.2)^2≤2*(p.1^2+p.2^2):=by nlinarith [sq_nonneg (p.1+p.2)]
    have U:|g (p.1-p.2)|≤C*(1+2*(p.1^2+p.2^2)):=(D _).trans (by gcongr)
    change ‖g (p.1-p.2)*A p.1*B p.2‖≤
        C*(‖A p.1‖*‖B p.2‖+2*(‖p.1^2*A p.1‖*‖B p.2‖+‖A p.1‖*‖p.2^2*B p.2‖))
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg p.1),abs_of_nonneg (sq_nonneg p.2)]
    calc
      _≤C*(1+2*(p.1^2+p.2^2))* |A p.1| * |B p.2|:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right U (abs_nonneg _)) (abs_nonneg _)
      _=_:=by ring
  apply H.congr
  filter_upwards with p
  unfold A B tiltedOrb
  ring

def pairReadout(s:ℝ)(p:ℝ×ℝ):ℝ:=MassKernel.kernel (s*(p.1-p.2))
def pairMixed(s t:ℝ)(p:ℝ×ℝ):ℝ:=pairReadout s p*(exp (t*p.1)+exp (t*p.2))
def tripleMixed(s t:ℝ)(p:tripleR):ℝ:=pairReadout s p.1*exp (t*p.2)

theorem gap_scaled_bound(s x:ℝ):|MassKernel.kernel (s*x)|≤(6*s^2*MassKernel.moment 3)*(1+x^2):=by
  have A:=bounds (s*x)
  rw [abs_of_nonneg A.1]
  have C:0≤MassKernel.moment 3:=MassEnvelope.moment_nn _
  nlinarith [A.2.1,mul_nonneg (show 0≤6*s^2 by positivity) C]

theorem pair_admissible(N:ℕ)(s:ℝ):jointAdmissible N (pairReadout s):=
  gap_admissible N (fun x↦MassKernel.kernel (s*x)) (MassAction.measurable_kernel.comp (by fun_prop)) (C:=6*s^2*MassKernel.moment 3)
    (by have H:=MassEnvelope.moment_nn 3;positivity) (gap_scaled_bound s)

theorem pair_mixed_admissible(N:ℕ)(s t:ℝ):jointAdmissible N (pairMixed s t):=by
  have M:Measurable (fun x↦MassKernel.kernel (s*x)):=MassAction.measurable_kernel.comp (by fun_prop)
  have A:=gap_tilt_admissible N (fun x↦MassKernel.kernel (s*x)) M t 0 (C:=6*s^2*MassKernel.moment 3)
    (by have H:=MassEnvelope.moment_nn 3;positivity) (gap_scaled_bound s)
  have B:=gap_tilt_admissible N (fun x↦MassKernel.kernel (s*x)) M 0 t (C:=6*s^2*MassKernel.moment 3)
    (by have H:=MassEnvelope.moment_nn 3;positivity) (gap_scaled_bound s)
  intro a b c d
  apply ((A a b c d).add (B a b c d)).congr
  filter_upwards with p
  simp only [Pi.add_apply,zero_mul,exp_zero,mul_one]
  unfold pairMixed pairReadout
  ring

theorem triple_mixed_admissible(N:ℕ)(s t:ℝ):tripleAdmissible N (tripleMixed s t):=by
  intro a b
  have H:=((pair_admissible N s) (a 0) (b 0) (a 1) (b 1)).mul_prod (tilted_orb_zero_int (a 2) (b 2) t)
  apply H.congr
  filter_upwards with p
  unfold tripleMixed testProd tiltedOrb coords
  rw [Fin.prod_univ_three]
  change pairReadout s p.1*orbitalPair (a 0) (b 0) p.1.1*orbitalPair (a 1) (b 1) p.1.2*
    (orbitalPair (a 2) (b 2) p.2*exp (t*p.2))= pairReadout s p.1*exp (t*p.2)*
    (orbitalPair (a 0) (b 0) p.1.1*orbitalPair (a 1) (b 1) p.1.2*orbitalPair (a 2) (b 2) p.2)
  ring

#print axioms triple_mixed_admissible
end AdS5CFT4.Localization.MassWilson
