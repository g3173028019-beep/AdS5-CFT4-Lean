import AdS5CFT4.Protected.TenGreenZonalProjector
import AdS4CFT3.SphereInvariance

/-! The measured zonal reproducing kernel also annihilates every other
harmonic degree. Odd total degree vanishes by the actual antipodal
measure-preserving isometry; even different degrees vanish by the
true radial moment and harmonic contraction zero theorem. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Zonal
open KK.Polarization RoundFive RoundFive.GeneralMoment MixedExchange MvPolynomial
open AdS4CFT3.SphereInvariance MeasureTheory
open scoped ComplexConjugate
def anti:S≃ₜ S:=onSphere (LinearIsometryEquiv.neg ℝ :T≃ₗᵢ[ℝ]T)
lemma anti_measure : MeasurePreserving anti angular angular:=angular_preserving _
lemma real6_anti(s:S):real6 (anti s)=(-1:ℂ) • real6 s:=by
  funext i
  fin_cases i <;>simp [real6,anti,onSphere,PiLp.neg_apply]
theorem odd_moment (r:ℕ)(F:P)(HF:F.IsHomogeneous (2*r+1)):sphereI F=0:=by
  rw [sphereI_read]
  have E:=anti_measure.integral_comp anti.measurableEmbedding (fun s:S=>eval (real6 s) F)
  simp_rw [real6_anti,HF.eval_smul,pow_succ,pow_mul,show (-1:ℂ)^2=1 by norm_num,one_pow,one_mul,neg_one_mul,integral_neg] at E
  linear_combination -E/2
lemma pair_unequal_ordered (k j:ℕ)(F G:P)(HF:F.IsHomogeneous k)(HG:G.IsHomogeneous j)
    (L:lap F=0)(h:j<k):
    (∫s:S,conj (eval (real6 s) F)*eval (real6 s) G ∂angular)=0:=by
  have A:(conjPoly F*G).IsHomogeneous (k+j):=(conj_hom F k HF).mul HG
  have H:sphereI (conjPoly F*G)=0:=by
    let r:ℕ:=(k+j)/2
    by_cases e:k+j=2*r
    · rw [real_moment r _ (e ▸ A),harmonic_high_zero r k F G (by dsimp [r];omega) HF L,mul_zero]
    · have E:k+j=2*r+1:=by dsimp [r] at *;omega
      exact odd_moment r _ (E ▸ A)
  rw [sphereI_read] at H
  simpa only [map_mul,real_eval_conj] using H
theorem pair_unequal (k j:ℕ)(F G:P)(HF:F.IsHomogeneous k)(HG:G.IsHomogeneous j)
    (L:lap F=0)(M:lap G=0)(h:j≠k):
    (∫s:S,conj (eval (real6 s) F)*eval (real6 s) G ∂angular)=0:=by
  rcases lt_or_gt_of_ne h with c|c
  · exact pair_unequal_ordered k j F G HF HG L c
  · have E:=congrArg (starRingEnd ℂ) (pair_unequal_ordered j k G F HG HF M c)
    rw [←integral_conj,map_zero] at E
    simpa only [map_mul,starRingEnd_self_apply,mul_comm] using E
theorem projector_all_degrees (s:S)(k j:ℕ)(F:P)(HF:F.IsHomogeneous j)(L:lap F=0):
    (∫t:S,conj (projector s t k)*eval (real6 t) F ∂angular)=
      if j=k then eval (real6 s) F else 0:=by
   split
   · rename_i e;subst j;exact actual_projector s k F HF L
   · rename_i h
     simp only [projector,map_mul,mul_assoc]
     rw [integral_const_mul,pair_unequal k j _ F (solid_hom _ _) HF (solid_harm _ _) L h,mul_zero]
#print axioms odd_moment
#print axioms projector_all_degrees
end AdS5CFT4.Protected.TenGreen.Zonal
