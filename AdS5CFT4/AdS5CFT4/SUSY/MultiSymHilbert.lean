import AdS5CFT4.SUSY.MultiSymPolynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis

/-! Genuine multigraded Weyl invariant polynomial vector space.
For each fixed N and multidegree m the full basis consists of
orbit sums of the physical commuting-diagonal scalar monomials.
All polynomial coefficients, including arbitrary complex finite
superpositions, are accounted for in both directions. The
finite-rank Hilbert coefficient is a natural cardinality, not
a large-N idealized KK count. -/
noncomputable section
open BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.MultiSym
def gradedInvariants(N:ℕ)(m:Grade):Submodule ℂ (Poly N) where
 carrier:={p|HasGrade m p ∧ WeylInvariant p}
 zero_mem':=by constructor <;>intro <;>simp
 add_mem':=by
  intro p q hp hq
  change HasGrade m p ∧ WeylInvariant p at hp
  change HasGrade m q ∧ WeylInvariant q at hq
  change HasGrade m (p+q) ∧ WeylInvariant (p+q)
  constructor
  · intro e h;rw [MvPolynomial.coeff_add,hp.1 e h,hq.1 e h,add_zero]
  · intro σ;rw [map_add,hp.2 σ,hq.2 σ]
 smul_mem':=by
  intro r p hp
  change HasGrade m p ∧ WeylInvariant p at hp
  change HasGrade m (r • p) ∧ WeylInvariant (r • p)
  constructor
  · intro e h;simp [MvPolynomial.coeff_smul,hp.1 e h]
  · intro σ;rw [map_smul,hp.2 σ]
lemma perm_occ{N:ℕ}{m:Grade}(σ:Equiv.Perm (Fin N))(a:Allocation N m):
 occupancy (permute σ a)=occupancy a:=(same_orbit _ _).mpr ⟨σ,rfl⟩
def writeInvariant{N:ℕ}{m:Grade}(c:Occupancy N m→ℂ):gradedInvariants N m:=
 ⟨polynomial (fun a=>c (occupancy a)),polynomial_grade _,polynomial_invariant _ (by intro σ a;rw [perm_occ])⟩
def readInvariant{N:ℕ}{m:Grade}(p:gradedInvariants N m)(k:Occupancy N m):ℂ:=
 readCoeff p.val (representative k)
lemma read_write{N:ℕ}{m:Grade}(c:Occupancy N m→ℂ):readInvariant (writeInvariant c)=c:=by
 funext k
 change readCoeff (polynomial (fun a=>c (occupancy a))) (representative k)=c k
 rw [read_polynomial,occupancy_representative]
lemma invariant_orbit_coeff{N:ℕ}{m:Grade}(p:gradedInvariants N m)(a:Allocation N m):
 readCoeff p.val (representative (occupancy a))=readCoeff p.val a:=by
 have E:occupancy a=occupancy (representative (occupancy a)):=by rw [occupancy_representative]
 obtain ⟨σ,H⟩:∃σ,permute σ (representative (occupancy a))=a:=(same_orbit _ _).mp E
 have Q:=invariant_read p.val p.property.2 σ (representative (occupancy a))
 rwa [H,eq_comm] at Q
lemma write_read{N:ℕ}{m:Grade}(p:gradedInvariants N m):writeInvariant (readInvariant p)=p:=by
 apply Subtype.ext
 change polynomial (fun a=>readCoeff p.val (representative (occupancy a)))=p.val
 have E:(fun a=>readCoeff p.val (representative (occupancy a)))=readCoeff p.val:=
   funext (invariant_orbit_coeff p)
 rw [E,polynomial_read _ p.property.1]

def coefficientEquiv(N:ℕ)(m:Grade):(Occupancy N m→ℂ)≃ₗ[ℂ]gradedInvariants N m where
 toFun:=writeInvariant
 invFun:=readInvariant
 left_inv:=read_write
 right_inv:=write_read
 map_add' c d:=by
  apply Subtype.ext
  change polynomial (fun a=>(c+d) (occupancy a))=
    polynomial (fun a=>c (occupancy a))+polynomial (fun a=>d (occupancy a))
  unfold polynomial
  simp [Pi.add_apply,Finset.sum_add_distrib]
 map_smul' z c:=by
  apply Subtype.ext
  change polynomial (fun a=>(z • c) (occupancy a))=z • polynomial (fun a=>c (occupancy a))
  unfold polynomial
  simp only [Pi.smul_apply,Finset.smul_sum,smul_monomial,smul_eq_mul]
theorem Hilbert_coefficient(N:ℕ)(m:Grade):Module.finrank ℂ (gradedInvariants N m)=Fintype.card (Occupancy N m):=by
 rw [←LinearEquiv.finrank_eq (coefficientEquiv N m),Module.finrank_pi_fintype]
 simp

def orbitBasis(N:ℕ)(m:Grade):Module.Basis (Occupancy N m) ℂ (gradedInvariants N m):=
 (Pi.basisFun ℂ (Occupancy N m)).map (coefficientEquiv N m)
theorem orbitBasis_formula(N:ℕ)(m:Grade)(k:Occupancy N m):
 (orbitBasis N m k).val=∑a:Allocation N m,monomial (exponent a) (if occupancy a=k then 1 else 0):=by
 classical
 rw [orbitBasis,Module.Basis.map_apply,Pi.basisFun_apply]
 change polynomial (fun a=>(Pi.single k (1:ℂ):Occupancy N m→ℂ) (occupancy a))=_
 simp [polynomial,Pi.single_apply]
#print axioms coefficientEquiv
#print axioms Hilbert_coefficient
#print axioms orbitBasis_formula
end AdS5CFT4.SUSY.MultiSym
