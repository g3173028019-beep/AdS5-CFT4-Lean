import AdS5CFT4.Perturbative.NearBMNFiniteBoxNormal
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Original quartic source is genuinely degree four at finite
box momenta. This supplies the hypothesis of the independent
normal-ordered occupation selection, not a guessed monomial. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN.FiniteBox
open Complex MvPolynomial Finsupp

theorem bi_homogeneous(f:BForm):(bi f).IsHomogeneous 2:=by
  unfold bi
  apply IsHomogeneous.sum
  intro ij _
  apply isHomogeneous_monomial
  simp

theorem scaled_product(c:ℂ)(f g:BForm):(C c*(bi f*bi g)).IsHomogeneous 4:=
  ((bi_homogeneous f).mul (bi_homogeneous g)).C_mul c

theorem independent_homogeneous(Y Z:BForm)(e p:Mom):
    (independentPart Y Z e p).IsHomogeneous 4:=by
  unfold independentPart E2 P2
  have A:=scaled_product (-1/2) Y (weighted Y p p)
  have B:=scaled_product (1/2) Z (weighted Z p p)
  have C0:=((bi_homogeneous Y).mul ((bi_homogeneous (weighted Z e e)).add
    (bi_homogeneous (weighted Z p p)))).C_mul (1/4)
  have D:=((bi_homogeneous Z).mul ((bi_homogeneous (weighted Y e e)).add
    (bi_homogeneous (weighted Y p p)))).C_mul (1/4)
  simpa only [mul_assoc] using ((A.add B).sub C0).add D

theorem gauge_homogeneous(a:ℂ)(f:BForm)(e p:Mom):(gaugePart a f e p).IsHomogeneous 4:=by
  rw [gauge_expanded]
  unfold E2 P2 EP
  refine (IsHomogeneous.C_mul ?_ _) 
  have A:=((bi_homogeneous f).mul (bi_homogeneous f)).neg
  have B:=(bi_homogeneous (weighted f e e)).mul (bi_homogeneous (weighted f e e))
  have C0:=(bi_homogeneous (weighted f p p)).mul (bi_homogeneous (weighted f p p))
  have D:=((bi_homogeneous (weighted f e e)).mul (bi_homogeneous (weighted f p p))).C_mul 2
  have E:=((bi_homogeneous (weighted f e p)).mul (bi_homogeneous (weighted f e p))).C_mul 4
  exact (((A.add B).add C0).add D).sub E

theorem action_homogeneous(a:ℂ)(Y Z:BForm)(e p:Mom):
    (sourceAction a Y Z e p).IsHomogeneous 4:=by
  rw [actual_action_split]
  exact (independent_homogeneous Y Z e p).add (gauge_homogeneous a _ e p)

theorem action_quartic(a:ℂ)(Y Z:BForm)(e p:Mom)(d:Fin 4→₀ℕ)
    (hd:d∈(sourceAction a Y Z e p).support):quarticLabel d:=by
  have H: d.degree=4:=by
    rw [Finsupp.degree_eq_weight_one]
    exact (action_homogeneous a Y Z e p) (MvPolynomial.mem_support_iff.mp hd)
  unfold quarticLabel
  simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype,Fin.sum_univ_succ,Nat.add_assoc] using H

#print axioms action_quartic
end AdS5CFT4.Perturbative.NearBMN.FiniteBox
