import AdS5CFT4.Localization.SelectedHermiteKernel
import AdS5CFT4.Localization.JointHermiteGap
/-! The true selected-orbital gap density is a finite Hermite
polynomial over the variance-two Gaussian. Reuse the genuine
independent gap/center chart and finite coefficient integration from
the general Gaussian formalization; only the actual occupied modes
are changed. This provides a complete noncompact pair test readout,
not an inferred Dyson/large-rank density. -/
open MeasureTheory ProbabilityTheory Finset Real
noncomputable section
namespace AdS5CFT4.Localization.SelectedJoint
open JointHermite
def polynomialKernel{N:ℕ}(ν:Fin N→ℕ)(v w:P2):P2:=
  ∑i:Fin N,HP (ν i) v*HP (ν i) w*MvPolynomial.C (1/((ν i).factorial:ℝ))
lemma polynomial_kernel_eval{N:ℕ}(ν:Fin N→ℕ)(v w:P2)(a:Fin 2→ℝ):
    MvPolynomial.eval a (polynomialKernel ν v w)=kernel ν (MvPolynomial.eval a v) (MvPolynomial.eval a w):=by
  unfold polynomialKernel kernel term
  simp only [map_sum,map_mul,eval_HP,MvPolynomial.eval_C,WilsonMultiplicative.hfun]
  apply sum_congr rfl
  intro i _
  ring
def pairPoly{N:ℕ}(ν:Fin N→ℕ):P2:=
  polynomialKernel ν xP xP*polynomialKernel ν yP yP-(polynomialKernel ν xP yP)^2
lemma pairPoly_read{N:ℕ}(ν:Fin N→ℕ)(z c:ℝ):
    MvPolynomial.eval ![z,c] (pairPoly ν)=pair ν ((c+z)/2) ((c-z)/2):=by
  unfold pairPoly pair
  simp only [map_mul,map_sub,map_pow,polynomial_kernel_eval,eval_xP,eval_yP]
def gapPoly{N:ℕ}(ν:Fin N→ℕ):Polynomial ℝ:=momentLower (pairPoly ν)
lemma gapPoly_read{N:ℕ}(ν:Fin N→ℕ)(z:ℝ):
    (gapPoly ν).eval z=∫c:ℝ,pair ν ((c+z)/2) ((c-z)/2) ∂gaussianReal 0 2:=by
  unfold gapPoly
  rw [integrate_coeff]
  simp_rw [pairPoly_read]
lemma gapPoly_nonneg{N:ℕ}(ν:Fin N→ℕ)(z:ℝ):0≤(gapPoly ν).eval z:=by
  rw [gapPoly_read]
  exact integral_nonneg (fun _↦pair_nonneg _ _ _)
lemma gapPoly_even{N:ℕ}(ν:Fin N→ℕ)(z:ℝ):(gapPoly ν).eval (-z)=(gapPoly ν).eval z:=by
  rw [gapPoly_read,gapPoly_read]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun c↦by
    change pair ν ((c + -z)/2) ((c - -z)/2)=pair ν ((c+z)/2) ((c-z)/2)
    rw [show (c + -z)/2=(c-z)/2 by ring,show (c - -z)/2=(c+z)/2 by ring,pair_symm ν])
def reversed{N:ℕ}(ν:Fin N→ℕ)(g:ℝ→ℝ)(p:ℝ×ℝ):ℝ:=
  g p.1*pair ν ((p.2+p.1)/2) ((p.2-p.1)/2)
lemma reversed_meas{N:ℕ}(ν:Fin N→ℕ)(g:ℝ→ℝ)(M:Measurable g):Measurable (reversed ν g):=by
  unfold reversed pair kernel term
  apply (M.comp measurable_fst).mul
  fun_prop
lemma reversed_pull{N:ℕ}(ν:Fin N→ℕ)(g:ℝ→ℝ):
    reversed ν g ∘ gapChart=(fun p:ℝ×ℝ↦g (p.1-p.2)*pair ν p.1 p.2):=by
  funext p
  change g (p.1-p.2)*pair ν ((p.1+p.2+(p.1-p.2))/2) ((p.1+p.2-(p.1-p.2))/2)=_
  rw [show (p.1+p.2+(p.1-p.2))/2=p.1 by ring,
    show (p.1+p.2-(p.1-p.2))/2=p.2 by ring]
lemma reversed_int{N:ℕ}(ν:Fin N→ℕ)(g:ℝ→ℝ)(M:Measurable g){C:ℝ}(C0:0≤C)
    (D:∀z,|g z|≤C*(1+z^2)):
    Integrable (reversed ν g) ((gaussianReal 0 2).prod (gaussianReal 0 2)):=by
  rw [←gapChart_law]
  apply (integrable_map_measure (reversed_meas ν g M).aestronglyMeasurable gapChart_measurable.aemeasurable).mpr
  rw [reversed_pull]
  exact pair_product_integrable ν _ (SelectedJoint.gap_admissible ν g M C0 D)
theorem actual_gap(n:ℕ)(ν:Fin (n+2)→ℕ)(V:Function.Injective ν)(g:ℝ→ℝ)(M:Measurable g)
    {C:ℝ}(C0:0≤C)(D:∀z,|g z|≤C*(1+z^2)):
    SelectedJoint.observed n ν (fun p↦g (p.1-p.2))=
      ∫z:ℝ,g z*(gapPoly ν).eval z ∂gaussianReal 0 2:=by
  rw [observed_kernel n ν V _ (SelectedJoint.gap_admissible ν g M C0 D),←reversed_pull]
  change (∫p,reversed ν g (gapChart p) ∂stdGaussian.prod stdGaussian)=_
  rw [←integral_map gapChart_measurable.aemeasurable (reversed_meas ν g M).aestronglyMeasurable,
    gapChart_law,integral_prod _ (reversed_int ν g M C0 D)]
  unfold reversed
  simp_rw [integral_const_mul,←gapPoly_read]
theorem actual_gap_int{N:ℕ}(ν:Fin N→ℕ)(g:ℝ→ℝ)(M:Measurable g){C:ℝ}(C0:0≤C)
    (D:∀z,|g z|≤C*(1+z^2)):
    Integrable (fun z:ℝ↦g z*(gapPoly ν).eval z) (gaussianReal 0 2):=by
  apply (reversed_int ν g M C0 D).integral_prod_left.congr
  exact Filter.Eventually.of_forall (fun z↦by
    change (∫c:ℝ,g z*pair ν ((c+z)/2) ((c-z)/2) ∂gaussianReal 0 2)=g z*(gapPoly ν).eval z
    rw [integral_const_mul,gapPoly_read])
#print axioms actual_gap
#print axioms actual_gap_int
end AdS5CFT4.Localization.SelectedJoint
