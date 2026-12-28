import AdS5CFT4.SUSY.FullMixedFockTensor
/-! Actual ordered normalized creation words measured in the
true bosonic/exterior occupation basis. Every nonzero word has
one combined mode-count, exactly its literal word occurrence
count; repeated odd variables can make the word zero.
No commuting approximation for fermions is used. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open DerivativeFermion (ebasis ixEquiv χ)
open scoped Classical
abbrev FS (L N:ℕ):=Finset (DerivativeFermion.Ix L N)
def basisState {K L N:ℕ}(o:Occ K N)(s:FS L N):Mix K L N:=
  Finsupp.single o (ebasis L N s)
def basisCount {K L N:ℕ}(o:Occ K N)(s:FS L N):MMode K L N→ℕ
  | (.inl a,i,j)=>o (a,i,j)
  | (.inr a,i,j)=>if ixEquiv L N (a,i,j)∈s then 1 else 0

theorem empty_fermion_basis (L N:ℕ):ebasis L N ∅=1:=by
  unfold ebasis
  rw [ExteriorAlgebra.basis_apply]
  simp

theorem word_occupations {K L N:ℕ}(w:Word K L N):
    wordState w=0∨∃(o:Occ K N)(s:FS L N)(c:ℂ),
      wordState w=c • basisState o s ∧ ∀p:MMode K L N,basisCount o s p=w.count p:=by
  induction w with
  | nil=>
    refine Or.inr ⟨0,∅,1,?_,?_⟩
    · simp [wordState,vacuum,basisState,empty_fermion_basis]
    · intro p
      rcases p with ⟨a,i,j⟩
      cases a <;>simp [basisCount]
  | cons p w IH=>
    rcases IH with H|⟨o,s,c,H,D⟩
    · exact Or.inl (by rw [wordState,H,map_zero])
    · rw [wordState,H,map_smul]
      rcases p with ⟨a,i,j⟩
      cases a with
      | inl a=>
        refine Or.inr ⟨up (a,i,j) o,s,c,?_,?_⟩
        · rw [create,basisState,BC_single]
          rfl
        · intro p
          rcases p with ⟨b,r,t⟩
          cases b with
          | inl b=>
            rw [basisCount,up_read,show o (b,r,t)=w.count ((Sum.inl b,r,t):MMode K L N) from D ((Sum.inl b,r,t):MMode K L N)]
            by_cases J:((a,i,j):Color K N)=(b,r,t)
            · simp only [Prod.mk.injEq] at J
              obtain ⟨rfl,rfl,rfl⟩:=J
              simp [Nat.add_comm]
            · have JM:((Sum.inl a,i,j):MMode K L N)≠(Sum.inl b,r,t):=by
                intro X
                apply J
                exact congrArg (fun p:MMode K L N=>(Sum.elim id (fun _=>a) p.1,p.2)) X
              simp [J,JM,Ne.symm JM]
          | inr b=>
            rw [show basisCount (up (a,i,j) o) s (Sum.inr b,r,t)=basisCount o s (Sum.inr b,r,t) from rfl,D]
            simp [List.count_cons]
      | inr a=>
        let r:=ixEquiv L N (a,i,j)
        by_cases R:r∈s
        · left
          have Z:=DerivativeFermion.C_basis_present r s R
          rw [show (ixEquiv L N).symm r=(a,i,j) by simp [r]] at Z
          simp [create,FC,basisState,FCraw_single,DerivativeFermion.C,LinearMap.mulLeft_apply,Z]
        · obtain ⟨ε,_,E⟩:=DerivativeFermion.C_basis_absent r s R
          rw [show (ixEquiv L N).symm r=(a,i,j) by simp [r]] at E
          refine Or.inr ⟨o,Insert.insert r s,c*((fscale (a,i,j))⁻¹*ε),?_,?_⟩
          · simp [create,FC,basisState,FCraw_single,DerivativeFermion.C,LinearMap.mulLeft_apply,E,smul_smul,
              ←Finsupp.single_smul]
          · intro p
            rcases p with ⟨b,x,y⟩
            cases b with
            | inl b=>
              rw [show basisCount o (Insert.insert r s) (Sum.inl b,x,y)=basisCount o s (Sum.inl b,x,y) from rfl,D]
              simp [List.count_cons]
            | inr b=>
              by_cases J:((a,i,j):Odd L N)=(b,x,y)
              · simp only [Prod.mk.injEq] at J
                obtain ⟨rfl,rfl,rfl⟩:=J
                have T:=D ((Sum.inr a,i,j):MMode K L N)
                change (if r∈s then 1 else 0)=_ at T
                simp [basisCount,R,r,List.count_cons,←T]
              · have W:r≠ixEquiv L N (b,x,y):=fun E=>J ((ixEquiv L N).injective E)
                have T:=D ((Sum.inr b,x,y):MMode K L N)
                simp only [basisCount] at T ⊢
                have JM:((Sum.inr a,i,j):MMode K L N)≠(Sum.inr b,x,y):=by
                  intro X
                  apply J
                  exact congrArg (fun p:MMode K L N=>(Sum.elim (fun _=>a) id p.1,p.2)) X
                simp only [Finset.mem_insert,Ne.symm W,false_or]
                rw [T]
                simp [JM,Ne.symm JM]

def basisMask {K L N:ℕ}(P:Occ K N→FS L N→Prop):Op K L N:=
  Finsupp.lsum ℂ (fun o=>(Finsupp.lsingle o).comp
    ((ebasis L N).constr ℂ (fun s=>if P o s then ebasis L N s else 0)))
theorem mask_basis {K L N:ℕ}(P:Occ K N→FS L N→Prop)(o:Occ K N)(s:FS L N):
    basisMask P (basisState o s)=if P o s then basisState o s else 0:=by
  unfold basisMask basisState
  rw [Finsupp.lsum_single]
  change Finsupp.single o ((ebasis L N).constr ℂ _ (ebasis L N s))=_
  rw [Module.Basis.constr_basis]
  split <;>simp_all

theorem mask_word {K L N:ℕ}(P:(MMode K L N→ℕ)→Prop)(w:Word K L N):
    basisMask (fun o s=>P (basisCount o s)) (wordState w)=
    if P (fun p=>w.count p) then wordState w else 0:=by
  rcases word_occupations w with H|⟨o,s,c,H,D⟩
  · rw [H,map_zero]
    split <;>rfl
  · rw [H,map_smul,mask_basis,funext D]
    split <;>simp_all


#print axioms word_occupations
#print axioms mask_basis
end AdS5CFT4.SUSY.FullMixed
