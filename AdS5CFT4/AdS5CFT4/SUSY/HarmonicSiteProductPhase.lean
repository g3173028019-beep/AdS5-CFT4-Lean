import AdS5CFT4.SUSY.HarmonicSiteMark
/-! The arbitrary canonical ordering of the true exterior
occupation basis may interleave two sites. Correct it by the
actual exterior shuffle sign of the disjoint site occupancies,
rather than silently identifying that basis with a graded tensor
product in a chosen site order. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset MvPolynomial
open scoped Classical TensorProduct BigOperators
local instance siteProductOrder : LinearOrder (Bool×Fin 4):=LinearOrder.lift'
    (Fintype.equivFin (Bool×Fin 4)) (Fintype.equivFin _).injective

def emptySite:SiteOcc:=(fun _=>0,fun _=>false)
def leftPacket (u:SiteOcc):Occ:=pairRead u emptySite
def rightPacket (v:SiteOcc):Occ:=pairRead emptySite v

lemma disjoint_sites (u v:SiteOcc):Disjoint (leftPacket u).2 (rightPacket v).2 := by
  rw [Finset.disjoint_left]
  rintro ⟨s,q⟩ H J
  cases s <;> simp [leftPacket,rightPacket,pairRead_fer,emptySite] at H J

lemma site_union (u v:SiteOcc):
    (leftPacket u).2 ∪ (rightPacket v).2=(pairRead u v).2 := by
  ext p
  rcases p with ⟨s,q⟩
  cases s <;> simp [leftPacket,rightPacket,pairRead_fer,emptySite]

lemma site_bos_add (u v:SiteOcc):
    (leftPacket u).1+(rightPacket v).1=(pairRead u v).1 := by
  apply Finsupp.ext
  rintro ⟨s,q⟩
  cases s <;> simp [leftPacket,rightPacket,pairRead_bos,emptySite]

def shuffleSign (u v:SiteOcc):ℤˣ := (Set.powersetCard.permOfDisjoint
    (s:=⟨(leftPacket u).2,rfl⟩) (t:=⟨(rightPacket v).2,rfl⟩)
    (disjoint_sites u v)).sign

theorem exterior_site_product (u v:SiteOcc):
    exteriorBasis (leftPacket u).2*exteriorBasis (rightPacket v).2 =
      shuffleSign u v • exteriorBasis (pairRead u v).2 := by
  let s:Set.powersetCard (Bool×Fin 4) (leftPacket u).2.card:=⟨(leftPacket u).2,rfl⟩
  let t:Set.powersetCard (Bool×Fin 4) (rightPacket v).2.card:=⟨(rightPacket v).2,rfl⟩
  have E:=ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun ℂ (Bool×Fin 4)) s t (disjoint_sites u v)
  change exteriorBasis (leftPacket u).2*exteriorBasis (rightPacket v).2 =
    shuffleSign u v • exteriorBasis ((leftPacket u).2.disjUnion (rightPacket v).2 (disjoint_sites u v)) at E
  rw [Finset.disjUnion_eq_union,site_union] at E
  exact E

def orderedSiteProduct (u v:SiteOcc):PairFock:=basis (leftPacket u)*basis (rightPacket v)

theorem ordered_site_product (u v:SiteOcc):
    orderedSiteProduct u v=shuffleSign u v • basis (pairRead u v) := by
  have B (o:Occ):basis o=monomial o.1 (1:ℂ)⊗ₜ[ℂ]exteriorBasis o.2 := by
    rcases o with ⟨m,s⟩
    unfold basis
    simp
  rw [orderedSiteProduct,B,B,B,Algebra.TensorProduct.tmul_mul_tmul,monomial_mul,one_mul,
    site_bos_add,exterior_site_product]
  rcases Int.units_eq_one_or (shuffleSign u v) with H|H <;> simp [H,TensorProduct.tmul_neg]

#print axioms exterior_site_product
#print axioms ordered_site_product
end AdS5CFT4.SUSY.HarmonicPair
