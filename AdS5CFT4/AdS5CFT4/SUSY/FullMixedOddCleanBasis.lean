import AdS5CFT4.SUSY.FullMixedOddOrbitSign
import AdS5CFT4.SUSY.FullMixedInventoryLine
/-! A tuple of distinct physical odd modes is nonzero in
the actual normalized exterior Fock space: the measured
creation signs are ±1 and each normalization is nonzero.
This supplies a true nonzero clean marker, not a formal
necklace independence assumption. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open DerivativeFermion (ixEquiv ebasis)
open scoped Classical

theorem odd_list_basis {K L N:ℕ}(w:List (Odd L N))(H:w.Nodup):
    ∃c:ℂ,c≠0 ∧ wordState (w.map (oddMode (K:=K)))=
      c • basisState (0:Occ K N) ((w.map (ixEquiv L N)).toFinset):=by
  induction w with
  | nil=>
    exact ⟨1,one_ne_zero,by simp [wordState,vacuum,basisState,empty_fermion_basis]⟩
  | cons p w IH=>
    rw [List.nodup_cons] at H
    obtain ⟨c,C,E⟩:=IH H.2
    have T:ixEquiv L N p∉(w.map (ixEquiv L N)).toFinset:=by
      simpa [List.mem_map] using H.1
    obtain ⟨ε,F,G⟩:=DerivativeFermion.C_basis_absent (ixEquiv L N p) _ T
    rw [(ixEquiv L N).symm_apply_apply p] at G
    have FN:ε≠0:=by rcases F with rfl|rfl <;> norm_num
    refine ⟨c*((fscale p)⁻¹*ε),mul_ne_zero C (mul_ne_zero (inv_ne_zero (fscale_ne p)) FN),?_⟩
    rw [List.map_cons,wordState,E,map_smul]
    rcases p with ⟨a,i,j⟩
    simp [oddMode,create,FC,basisState,FCraw_single,DerivativeFermion.C,LinearMap.mulLeft_apply,
      G,smul_smul,←Finsupp.single_smul]

theorem odd_tuple_nonzero {K L N m:ℕ}(f:Fin m→Odd L N)(I:Function.Injective f):
    wordState (List.ofFn (oddMode (K:=K)∘f))≠0:=by
  rw [←List.map_ofFn]
  obtain ⟨c,C,E⟩:=odd_list_basis (K:=K) (List.ofFn f) (List.nodup_ofFn.mpr I)
  rw [E]
  apply smul_ne_zero C
  simp [basisState,(ebasis L N).ne_zero]

#print axioms odd_list_basis
#print axioms odd_tuple_nonzero
end AdS5CFT4.SUSY.FullMixed
