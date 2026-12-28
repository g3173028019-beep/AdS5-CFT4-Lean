import AdS5CFT4.SUSY.FullMixedOddOrbitSign
/-! The actual mixed creation word separates into its commuting
polynomial factors and ordered exterior factors. Every ordinary
word permutation has the exact sign of the induced odd
subsequence permutation, measured by the true alternating map.
This is not a separate sign convention for abstract trace labels. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped Classical TensorProduct
open AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits (actual_Weyl_orbit_iff)
open MvPolynomial

def evenSlot {K L N:ℕ}:MMode K L N→Option (Color K N)
  | (.inl a,i,j)=>some (a,i,j)
  | (.inr _,_,_)=>none
def oddSlot {K L N:ℕ}:MMode K L N→Option (Odd L N)
  | (.inl _,_,_)=>none
  | (.inr a,i,j)=>some (a,i,j)
def evenList {K L N:ℕ}(w:Word K L N):List (Color K N):=w.filterMap evenSlot
def oddList {K L N:ℕ}(w:Word K L N):List (Odd L N):=w.filterMap oddSlot
def evenProduct {K L N:ℕ}(w:Word K L N):EPoly K N:=((evenList w).map X).prod
def oddProduct {K L N:ℕ}(w:Word K L N):F L N:=((oddList w).map (fun p=>ExteriorAlgebra.ι ℂ (oddVec p))).prod

theorem tensor_mixed_word {K L N:ℕ}(w:Word K L N):
    fockTensor K L N (wordState w)=evenProduct w ⊗ₜ[ℂ] oddProduct w:=by
  induction w with
  | nil=>simp [wordState,tensor_vacuum,evenProduct,oddProduct,evenList,oddList,Algebra.TensorProduct.one_def]
  | cons p w IH=>
    rw [wordState,tensor_create,IH]
    rcases p with ⟨a,i,j⟩
    cases a <;> simp [evenProduct,oddProduct,evenList,oddList,evenSlot,oddSlot,gen,
      oddVec,DerivativeFermion.χ,List.filterMap_cons,smul_mul_assoc,Algebra.TensorProduct.tmul_mul_tmul]

lemma oddProduct_alt {K L N:ℕ}(w:Word K L N):
    oddProduct w=(ExteriorAlgebra.ιMulti ℂ (oddList w).length) (oddVec∘(oddList w).get):=by
  rw [ExteriorAlgebra.ιMulti_apply,oddProduct]
  have T:List.ofFn (fun i=>ExteriorAlgebra.ι ℂ ((oddVec∘(oddList w).get) i))=
      List.map (fun p=>ExteriorAlgebra.ι ℂ (oddVec p)) (oddList w):=by
    change List.ofFn ((fun p=>ExteriorAlgebra.ι ℂ (oddVec p))∘(oddList w).get)=_
    rw [←List.map_ofFn,List.ofFn_get]
  rw [T]

theorem actual_mixed_reorder {K L N:ℕ}(w v:Word K L N)
    (E:(evenList v).Perm (evenList w))(τ:Equiv.Perm (Fin (oddList w).length))
    (O:oddList v=List.ofFn ((oddList w).get∘τ)):
    wordState v=Equiv.Perm.sign τ • wordState w:=by
  have A:evenProduct v=evenProduct w:=(E.map X).prod_eq
  have B:oddProduct v=Equiv.Perm.sign τ • oddProduct w:=by
    unfold oddProduct
    rw [O,List.map_ofFn]
    change (List.ofFn (fun i=>ExteriorAlgebra.ι ℂ ((oddVec∘(oddList w).get∘τ) i))).prod=_
    rw [←ExteriorAlgebra.ιMulti_apply,←Function.comp_assoc]
    have H:=(ExteriorAlgebra.ιMulti ℂ (oddList w).length).map_perm (oddVec∘(oddList w).get) τ
    rw [H]
    congr 1
    exact (oddProduct_alt w).symm
  apply (fockTensor K L N).injective
  rw [tensor_mixed_word,A,B]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with S|S
  · simp [S,tensor_mixed_word]
  · simp [S,tensor_mixed_word,TensorProduct.tmul_neg]

theorem actual_word_permutation {K L N:ℕ}(w v:Word K L N)(P:v.Perm w):
    ∃τ:Equiv.Perm (Fin (oddList w).length),
      oddList v=List.ofFn ((oddList w).get∘τ) ∧ wordState v=Equiv.Perm.sign τ • wordState w:=by
  have E:(evenList v).Perm (evenList w):=P.filterMap _
  have O:(oddList v).Perm (oddList w):=P.filterMap _
  let f:Fin (oddList w).length→Odd L N:=(oddList w).get
  let g:Fin (oddList w).length→Odd L N:=fun i=>(oddList v).get (Fin.cast O.length_eq.symm i)
  have G:List.ofFn g=oddList v:=by
    calc
      _=List.ofFn (oddList v).get:=(List.ofFn_congr O.length_eq (oddList v).get).symm
      _=_:=List.ofFn_get _
  have H:∀p:Odd L N,(List.ofFn g).count p=(List.ofFn f).count p:=by
    intro p
    rw [G,show List.ofFn f=oddList w from List.ofFn_get _]
    exact O.count_eq p
  obtain ⟨τ,T⟩:=(actual_Weyl_orbit_iff g f).mp (count_bag_eq _ _ H)
  have W:oddList v=List.ofFn ((oddList w).get∘τ):=by
    rw [←G,T]
  exact ⟨τ,W,actual_mixed_reorder w v E τ W⟩

#print axioms tensor_mixed_word
#print axioms actual_mixed_reorder
#print axioms actual_word_permutation
end AdS5CFT4.SUSY.FullMixed
