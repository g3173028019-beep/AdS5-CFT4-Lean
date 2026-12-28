import AdS5CFT4.Perturbative.HolomorphicFtermDegree
/-! # Canonical one-loop representatives of the finite-color F quotient

All polynomials decompose into finitely many homogeneous components.
The previously established finite-dimensional kernel/range splitting
gives an exact unique zero-mode representative of each algebraic
F-term class. The map is linear, not an algebra homomorphism; the
ordinary product of two harmonic representatives need not be harmonic.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.HolomorphicFterm
open MvPolynomial Finset
variable {F ι : Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]

theorem Hmap_apply (p : Poly F ι) : Hmap p=H p := rfl

theorem all_representatives (p : Poly F ι) : ∃ q : Poly F ι,H q=0 ∧ p-q∈Fideal := by
  classical
  have E (n : ℕ) := homogeneous_representative (homogeneousComponent n p)
    (homogeneousComponent_isHomogeneous n p)
  choose q hq using E
  let s := range (p.totalDegree+1)
  refine ⟨∑ n∈s,q n,?_,?_⟩
  · rw [←Hmap_apply,map_sum]
    simp [Hmap_apply,fun n=>(hq n).2.1]
  · have h : ∑ n∈s,(homogeneousComponent n p-q n)∈(Fideal : Ideal (Poly F ι)) :=
      Submodule.sum_mem _ (fun i _ => (hq i).2.2)
    rw [Finset.sum_sub_distrib] at h
    have E : ∑ n∈s,homogeneousComponent n p=p := sum_homogeneousComponent p
    rw [E] at h
    exact h

/-- Existence and uniqueness for the *actual* quotient ring by the
literal finite-rank F-term equations. Distinct rank-specific relations
are automatically retained. -/
theorem canonical_representative (p : Poly F ι ⧸ Fideal) :
    ∃! q : Poly F ι, H q=0 ∧ Ideal.Quotient.mk Fideal q=p := by
  obtain ⟨r,rfl⟩:=Ideal.Quotient.mk_surjective p
  obtain ⟨q,hq,h⟩:=all_representatives r
  have Q : Ideal.Quotient.mk Fideal q=Ideal.Quotient.mk Fideal r := (Ideal.Quotient.eq.mpr h).symm
  exact ⟨q,⟨hq,Q⟩,fun s hs=>unique_representative _ _ hs.1 hq (hs.2.trans Q.symm)⟩

abbrev Harmonic (F ι : Type*) [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι] :=
  LinearMap.ker (Hmap (F:=F) (ι:=ι))

def quotientRead : Harmonic F ι →ₗ[ℂ] (Poly F ι ⧸ Fideal) :=
  (Ideal.Quotient.mkₐ ℂ Fideal).toLinearMap.comp (Harmonic F ι).subtype

theorem quotient_bijective : Function.Bijective (quotientRead (F:=F) (ι:=ι)) := by
  constructor
  · intro a b h
    apply Subtype.ext
    exact unique_representative _ _ (LinearMap.mem_ker.mp a.property)
      (LinearMap.mem_ker.mp b.property) h
  · intro p
    obtain ⟨q,hq,_⟩:=canonical_representative p
    exact ⟨⟨q,LinearMap.mem_ker.mpr hq.1⟩,hq.2⟩

def actualLinearDict : Harmonic F ι ≃ₗ[ℂ] (Poly F ι ⧸ Fideal) :=
  LinearEquiv.ofBijective quotientRead quotient_bijective

theorem actualLinearDict_read (p : Harmonic F ι) :
    actualLinearDict p=Ideal.Quotient.mk Fideal p.val := rfl

/-- Natural equivariance principle: once a concrete polynomial
symmetry preserves the F ideal and the actual H, the unique zero
representative commutes with that symmetry. No similarity covariance
is assumed as a theorem in this lemma. -/
theorem canonical_fixed {S : Poly F ι→ₗ[ℂ] Poly F ι}
    (hI : ∀ r∈(Fideal : Ideal (Poly F ι)),S r∈Fideal)
    (hH : ∀ r,H (S r)=S (H r))
    (p q : Poly F ι) (hp : S p=p) (hq : H q=0) (h : p-q∈Fideal) :
    S q=q := by
  have E:=hI (p-q) h
  rw [map_sub,hp] at E
  have hS : H (S q)=0 := by rw [hH,hq,map_zero]
  exact unique_representative (S q) q hS hq ((Ideal.Quotient.eq.mpr E).symm.trans (Ideal.Quotient.eq.mpr h))

#print axioms canonical_representative
#print axioms quotient_bijective
#print axioms actualLinearDict_read
#print axioms canonical_fixed
end AdS5CFT4.Perturbative.HolomorphicFterm
