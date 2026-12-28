import AdS5CFT4.Localization.IndexHaarFockRecurrence

/-! Isometric one-rank extension of literal circular Slater waves:
add a filled bottom mode and shift every old orbital up by one. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Complex Matrix Finset Finsupp
open SchurGas
open scoped ComplexConjugate

def extendTuple {N:ℕ} (a:Tuple N) : Tuple (N+1) :=
  Fin.cases 0 (fun i=>a i+1)

@[simp] theorem extendTuple_zero {N:ℕ} (a:Tuple N) : extendTuple a 0=0 := rfl
@[simp] theorem extendTuple_succ {N:ℕ} (a:Tuple N) (i:Fin N) :
    extendTuple a i.succ=a i+1 := rfl

theorem extendTuple_injective {N:ℕ} (a:Tuple N) : Function.Injective (extendTuple a) ↔ Function.Injective a := by
  constructor
  · intro h i j he
    have H : extendTuple a i.succ=extendTuple a j.succ := by simp [he]
    exact Fin.succ_injective _ (h H)
  · intro h i j he
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp at he ⊢
    exact h he

noncomputable def embed {N:ℕ} : State N→ₗ[ℂ] State (N+1) :=
  lift (fun a=>basis (extendTuple a))

@[simp] theorem embed_basis {N:ℕ} (a:Tuple N) :
    embed (basis a)=basis (extendTuple a) := lift_basis _ _

theorem embed_vacuum (N:ℕ) : embed (vacuum N)=vacuum (N+1) := by
  rw [vacuum,embed_basis,vacuum]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [sea]

theorem extend_overlap_det {N:ℕ} (a b:Tuple N) :
    (overlap (intTuple (extendTuple a)) (intTuple (extendTuple b))).det =
      (overlap (intTuple a) (intTuple b)).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single 0]
  · have E : (overlap (intTuple (extendTuple a)) (intTuple (extendTuple b))).submatrix
        Fin.succ (Fin.succAbove (0:Fin (N+1))) = overlap (intTuple a) (intTuple b) := by
      ext i j
      simp [overlap,intTuple,Matrix.submatrix_apply,Fin.succAbove_zero]
    simp only [Fin.val_zero,pow_zero,one_mul,E]
    simp [overlap,intTuple]
  · intro j hj hn
    have H : (overlap (intTuple (extendTuple a)) (intTuple (extendTuple b))) 0 j=0 := by
      cases j using Fin.cases
      · exact (hn rfl).elim
      · simp [overlap,intTuple]
    rw [H]
    simp
  · simp

theorem embed_pair {N:ℕ} (F G:State N) : pair (embed F) (embed G)=pair F G := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F H hF hH => simp [hF,hH]
  | single a c =>
    rw [←Finsupp.smul_single_one]
    change pair (embed (c•basis a)) (embed G)=pair (c•basis a) G
    simp only [map_smul,pair_smul_left]
    congr 1
    induction G using Finsupp.induction_linear with
    | zero => simp
    | add G H hG hH => simp only [map_add,pair_add_right,hG,hH]
    | single b z =>
      rw [←Finsupp.smul_single_one]
      change pair (embed (basis a)) (embed (z•basis b))=pair (basis a) (z•basis b)
      simp [extend_overlap_det]

theorem extend_raise {N:ℕ} (a:Tuple N) (i:Fin N) (l:ℕ) :
    raiseAt i.succ l (extendTuple a)=extendTuple (raiseAt i l a) := by
  funext j
  cases j using Fin.cases
  · simp [raiseAt,Ne.symm (Fin.succ_ne_zero i)]
  · rename_i j
    by_cases h:j=i
    · subst j; simp [raiseAt]; omega
    · have hn : j.succ≠i.succ := fun he=>h (Fin.succ_injective _ he)
      simp [raiseAt,h,hn]

#print axioms embed_pair
#print axioms extend_raise
end AdS5CFT4.Localization.IndexHaarStable
