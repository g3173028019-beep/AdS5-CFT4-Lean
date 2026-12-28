import AdS5CFT4.SUSY.HarmonicProductMark
import AdS5CFT4.SUSY.HarmonicSiteCutCharges
import AdS5CFT4.SUSY.HarmonicPhysicalDegreeBudget
import AdS5CFT4.SUSY.SingletonBargmannGram
import AdS5CFT4.SUSY.AllRankPhysicalEigenbasis
/-! Normalized contractions in the left and right site-product basis. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
theorem site_norm_singleton (u:SiteOcc):siteNorm u=Singleton.gramWeight (soloOccupation u) := by
  simp [siteNorm,Singleton.gramWeight,soloOccupation]
#print axioms site_norm_singleton
end AdS5CFT4.SUSY.HarmonicPair

namespace AdS5CFT4.SUSY.MarkedAngular
open FullMixed HarmonicPair
open scoped Classical BigOperators

lemma marker_phase_unit (D:ℕ) (u:LPair (evenCount D) (oddCount D)):
    star (markerPhase D u)*markerPhase D u=1 := by
  rcases complexShuffle_sign (siteLabelRead D u.1) (siteLabelRead D u.2) with H|H <;>
    unfold markerPhase <;> rw [H] <;> norm_num

theorem product_mark_orthonormal (D:ℕ):orthonormal (productMark D) := by
  intro u v
  rw [vector_prod_phase,vector_prod_phase,HarmonicPair.gram_smul_left,HarmonicPair.gram_smul_right,site_mark_orthonormal D u v]
  by_cases H:u=v
  · subst v
    simp; exact marker_phase_unit D u
  · simp [H]

def productDensity (D:ℕ):PairDensity (evenCount D) (oddCount D):=
  matrixRead (productMark D) integratedH

theorem product_density_Hermitian (D:ℕ):spinHerm (fun u v=>productDensity D u v):=
  compressed_spinHerm (productMark D) (product_mark_orthonormal D)
theorem product_density_even (D:ℕ):spinEven (fun u v=>productDensity D u v):=
  measured_density_even (productMark D) (site_mark_legal D)

theorem exact_product_density_read (D:ℕ) (u v:LPair (evenCount D) (oddCount D)):
    productDensity D u v=(markerPhase D u)⁻¹*markerPhase D v*siteDensity D u v := by
  change dual (productMark D) u (integratedH (vector (productMark D) v))=_
  simp only [dual_prod_phase,vector_prod_phase,map_smul,LinearMap.smul_apply,smul_eq_mul,
    siteDensity,matrixRead,Matrix.of_apply]
  ring

theorem product_degree_selection (D:ℕ) (u v:LPair (evenCount D) (oddCount D))
    (H:pairCharge (totalModeWeight D) u≠pairCharge (totalModeWeight D) v):
    productDensity D u v=0 := by
  rw [exact_product_density_read,exact_degree_selection D u v H,mul_zero]

theorem actual_product_grade_preserved (D N:ℕ) (v:Mix (evenCount D) (oddCount D) N) (e:ℂ)
    (H:chargeOp (totalModeWeight D) v=e • v):
    chargeOp (totalModeWeight D) (FullMixed.H (productDensity D) v)=
      e • FullMixed.H (productDensity D) v :=
  sector_preserved _ _ (product_degree_selection D) v e H

#print axioms product_mark_orthonormal
#print axioms product_density_Hermitian
#print axioms product_density_even
#print axioms actual_product_grade_preserved
end AdS5CFT4.SUSY.MarkedAngular
