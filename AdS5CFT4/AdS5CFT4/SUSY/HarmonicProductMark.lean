import AdS5CFT4.SUSY.HarmonicPairNormFactor
import AdS5CFT4.SUSY.HarmonicExactSiteCut
/-! Physical site-product convention for all finite legal marks.
Both the factorial normalization and the actual exterior shuffle
phase are measured in the original unrestricted pair algebra. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open scoped Classical TensorProduct
def complexShuffle (u v:SiteOcc):ℂ:=((shuffleSign u v:ℤ):ℂ)
lemma complexShuffle_sign (u v:SiteOcc):complexShuffle u v=1∨complexShuffle u v= -1:=by
  rcases Int.units_eq_one_or (shuffleSign u v) with H|H <;> simp [complexShuffle,H]
lemma complexShuffle_ne (u v:SiteOcc):complexShuffle u v≠0:=by
  rcases complexShuffle_sign u v with H|H <;> simp [H]
lemma ordered_site_complex (u v:SiteOcc):
    orderedSiteProduct u v=complexShuffle u v • basis (pairRead u v):=by
  rw [ordered_site_product]
  rcases Int.units_eq_one_or (shuffleSign u v) with H|H
  · simp [complexShuffle,H]
  · have E:complexShuffle u v=(-1:ℂ):=by simp [complexShuffle,H]
    rw [H,E]
    simp
    exact (neg_one_smul ℂ _).symm

def siteInvNorm (u:SiteOcc):ℂ:=((Real.sqrt (siteNorm u):ℝ):ℂ)⁻¹
lemma siteInvNorm_ne (u:SiteOcc):siteInvNorm u≠0:=
  inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (site_norm_pos u)).ne')
lemma product_norm_inv (u v:SiteOcc):siteInvNorm u*siteInvNorm v=
    ((Real.sqrt (normWeight (pairRead u v)):ℝ):ℂ)⁻¹ := by
  rw [norm_weight_factor,Real.sqrt_mul (site_norm_pos u).le,Complex.ofReal_mul,mul_inv_rev]
  unfold siteInvNorm
  rw [mul_comm]

def normalizedSiteProduct (u v:SiteOcc):PairFock:=
  (siteInvNorm u • basis (leftPacket u))*(siteInvNorm v • basis (rightPacket v))

theorem actual_normalized_product (u v:SiteOcc):
    normalizedSiteProduct u v=(complexShuffle u v *
      ((Real.sqrt (normWeight (pairRead u v)):ℝ):ℂ)⁻¹) • basis (pairRead u v) := by
  unfold normalizedSiteProduct
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  change (siteInvNorm u*siteInvNorm v) • orderedSiteProduct u v=_
  rw [ordered_site_complex,smul_smul,product_norm_inv,mul_comm]

#print axioms actual_normalized_product
end AdS5CFT4.SUSY.HarmonicPair

namespace AdS5CFT4.SUSY.MarkedAngular
open FullMixed HarmonicPair Finset
open scoped Classical BigOperators

def markerPhase (D:ℕ) (u:LPair (evenCount D) (oddCount D)):ℂ:=
  complexShuffle (siteLabelRead D u.1) (siteLabelRead D u.2)

def productMark (D:ℕ):Mark (evenCount D) (oddCount D) where
  read:=(siteMark D).read
  injective:=(siteMark D).injective
  scale u:=markerPhase D u * (siteMark D).scale u
  nonzero u:=mul_ne_zero (complexShuffle_ne _ _) ((siteMark D).nonzero u)
  physical:=(siteMark D).physical

theorem productMark_vector (D:ℕ) (u:LPair (evenCount D) (oddCount D)):
    vector (productMark D) u=normalizedSiteProduct (siteLabelRead D u.1) (siteLabelRead D u.2) :=
  (actual_normalized_product _ _).symm
lemma vector_prod_phase (D:ℕ) (u:LPair (evenCount D) (oddCount D)):
    vector (productMark D) u=markerPhase D u • vector (siteMark D) u := by
  rw [vector,vector,smul_smul]
  rfl
lemma dual_prod_phase (D:ℕ) (u:LPair (evenCount D) (oddCount D)):
    dual (productMark D) u=(markerPhase D u)⁻¹ • dual (siteMark D) u := by
  rw [dual,dual,smul_smul]
  change (markerPhase D u * (siteMark D).scale u)⁻¹ • basis.coord ((siteMark D).read u)=_
  rw [mul_inv_rev,mul_comm]

theorem exact_product_cut (D:ℕ) (u:LPair (evenCount D) (oddCount D))
    (H:degree ((productMark D).read u)≤D):
    integratedH (vector (productMark D) u)=
      ∑v:LPair (evenCount D) (oddCount D),matrixRead (productMark D) integratedH v u • vector (productMark D) v := by
  rw [vector_prod_phase,map_smul,exact_angular_cut D u H,smul_sum]
  apply sum_congr rfl
  intro v _
  change markerPhase D u • ((dual (siteMark D) v (integratedH (vector (siteMark D) u))) •
    vector (siteMark D) v)=
    (dual (productMark D) v (integratedH (vector (productMark D) u))) • vector (productMark D) v
  simp only [vector_prod_phase D u,dual_prod_phase,vector_prod_phase D v,map_smul,LinearMap.smul_apply,
    smul_smul,smul_eq_mul]
  have J:markerPhase D v≠0:=complexShuffle_ne _ _
  congr 1
  field_simp

#print axioms productMark_vector
#print axioms exact_product_cut
end AdS5CFT4.SUSY.MarkedAngular
