import AdS5CFT4.Perturbative.HolomorphicTracelessHamiltonian
/-! # The actual SU(N) one-loop F-term quotient

Work in the subalgebra of genuine projected trace-free coordinates and
its own literal commutator ideal. Relate its ideal to the ambient one by
an actual algebra retraction; then transfer existence and uniqueness
using the Hamiltonian and projection identities, not a U(N) hypothesis.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.HolomorphicTraceless
open MvPolynomial Finset
open HolomorphicFterm
variable {F ι : Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι] [Nonempty ι]

def FidealSU : Ideal (Slice F ι) := Ideal.span (Set.range (fixedGen : Gen F ι→Slice F ι))

theorem FidealSU_val (p : Slice F ι) (hp : p∈FidealSU) : p.val∈Fideal := by
  change p∈Submodule.span (Slice F ι) (Set.range (fixedGen : Gen F ι→Slice F ι)) at hp
  induction hp using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨e,rfl⟩:=ha
    exact gen_mem e
  | zero => simp
  | add p q _ _ hp hq => exact Ideal.add_mem _ hp hq
  | smul c p _ hp => exact Ideal.mul_mem_left _ c.val hp

theorem projected_ideal (p : Poly F ι) (hp : p∈Fideal) : projected p∈FidealSU := by
  change p∈Submodule.span (Poly F ι) (Set.range (gen : Gen F ι→Poly F ι)) at hp
  change P.rangeRestrict p∈FidealSU
  induction hp using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨e,rfl⟩ := ha
    have E : P.rangeRestrict (gen e)=fixedGen e := by
      apply Subtype.ext
      exact proj_gen e
    rw [E]
    exact Ideal.subset_span ⟨e,rfl⟩
  | zero => simp
  | add p q _ _ hp hq => rw [map_add];exact Ideal.add_mem _ hp hq
  | smul c p _ hp =>
    change P.rangeRestrict (c*p)∈FidealSU
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ hp

theorem actual_SU_ideal (p : Slice F ι) : p∈FidealSU↔p.val∈Fideal := by
  constructor
  · exact FidealSU_val p
  · intro h
    have E : projected p.val=p := Subtype.ext (slice_fixed p)
    exact E ▸ projected_ideal p.val h

theorem actual_SU_representatives (p : Slice F ι) :
    ∃! q : Slice F ι,HSU q=0 ∧ p-q∈FidealSU := by
  obtain ⟨r,hH,hI⟩ := all_representatives p.val
  let q := projected r
  have hq : HSU q=0 := by
    apply Subtype.ext
    change H (P r)=0
    rw [H_projection,hH,map_zero]
  have hF : p-q∈FidealSU := by
    have E := projected_ideal _ hI
    change P.rangeRestrict (p.val-r)∈FidealSU at E
    rw [map_sub,show P.rangeRestrict p.val=p from Subtype.ext (slice_fixed p)] at E
    exact E
  refine ⟨q,⟨hq,hF⟩,fun s hs=>?_⟩
  apply Subtype.ext
  apply unique_representative s.val q.val (congrArg Subtype.val hs.1) (congrArg Subtype.val hq)
  exact ((Ideal.Quotient.eq.mpr (FidealSU_val _ hs.2)).symm.trans
    (Ideal.Quotient.eq.mpr (FidealSU_val _ hF)))

/-- The genuine trace-free F-term quotient has one unique harmonic
representative per class, with its measured SU(N) Wick form. -/
theorem canonical_SU (p : Slice F ι ⧸ FidealSU) :
    ∃! q : Slice F ι,HSU q=0 ∧ Ideal.Quotient.mk FidealSU q=p := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨q,hq,hu⟩ := actual_SU_representatives r
  exact ⟨q,⟨hq.1,(Ideal.Quotient.eq.mpr hq.2).symm⟩,fun s hs=>
    hu s ⟨hs.1,Ideal.Quotient.eq.mp hs.2.symm⟩⟩

#print axioms actual_SU_ideal
#print axioms actual_SU_representatives
#print axioms canonical_SU
end AdS5CFT4.Perturbative.HolomorphicTraceless
