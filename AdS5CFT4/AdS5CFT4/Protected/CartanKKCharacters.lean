import AdS5CFT4.Protected.CartanAnomalyWeights
import Mathlib.Data.Fin.Rev
/-! # Actual Cartan cubic weights of conjugate SU(4) tableaux, at every KK level
Use strict columns in the four-letter alphabet and weakly increasing rows.
The row rule is the dominance of all prefixCount counts of neighboring columns;
the shape fixes the height. Complement each column in the four-dimensional
fundamental and reverse their order. This gives an actual character-weight
bijection, not the hypothesis that every conjugate tower has minus its index. -/
noncomputable section
namespace AdS5CFT4.Protected.Cartan.KK
open BigOperators Finset
abbrev Letter:=Fin 4
abbrev Col:=Finset Letter
def prefixCount (a:Col) (j:Letter):ℕ:=(a.filter (fun i=>i≤j)).card
def dominates (a b:Col):Prop:=∀ j,prefixCount b j≤prefixCount a j
instance (a b:Col):Decidable (dominates a b):=inferInstanceAs (Decidable (∀ j,prefixCount b j≤prefixCount a j))
lemma pref_compl (a:Col) (j:Letter):prefixCount aᶜ j+prefixCount a j=prefixCount univ j:=by
  unfold prefixCount
  have h:Disjoint (aᶜ.filter (fun i=>i≤j)) (a.filter (fun i=>i≤j)):=by
    rw [Finset.disjoint_left];intro i hi hj
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hj).1
  have all:aᶜ ∪ a=Finset.univ:=compl_sup_eq_top
  rw [←Finset.card_union_of_disjoint h,←Finset.filter_union,all]
lemma reverse_dom {a b:Col} (d:dominates a b):dominates bᶜ aᶜ:=by
  intro j;have p:=pref_compl a j;have q:=pref_compl b j;have k:=d j;omega
def cols {n:ℕ} (a b c:ℕ) (i:Fin n):ℕ:=if (i:ℕ)<c then 3 else if (i:ℕ)<c+b then 2 else 1
abbrev Y {n:ℕ} (a b c:ℕ):={v:Fin n→Col //
  (∀ i,(v i).card=cols a b c i) ∧ (∀ i j,i≤j→dominates (v i) (v j))}
lemma shape_flip {n a b c:ℕ} (h:n=a+b+c) (i:Fin n):
    4-cols a b c i.rev=cols c b a i:=by
  unfold cols;rw [Fin.val_rev];split_ifs <;> omega
def reverseY {a b c n:ℕ} (h:n=a+b+c) (y:Y (n:=n) a b c):Y (n:=n) c b a:=
  ⟨fun i=>(y.1 i.rev)ᶜ,fun i=>by rw [Finset.card_compl,y.2.1];exact shape_flip h i,
    fun i j hij=>reverse_dom (y.2.2 _ _ (Fin.rev_le_rev.mpr hij))⟩
def dualY {a b c n:ℕ} (h:n=a+b+c):Y (n:=n) a b c ≃ Y (n:=n) c b a where
  toFun:=reverseY h
  invFun:=reverseY (by omega)
  left_inv y:=by apply Subtype.ext;ext i j;simp [reverseY]
  right_inv y:=by apply Subtype.ext;ext i j;simp [reverseY]
def colWeight (t:ThreeR) (C:Col):ℝ:=∑ i∈C,weights t i
lemma dualWeight (t:ThreeR) (C:Col):colWeight t Cᶜ= -colWeight t C:=by
  have e:=Finset.sum_compl_add_sum C (weights t);rw [trace_zero] at e
  exact eq_neg_of_add_eq_zero_left e
def weight {a b c n:ℕ} (t:ThreeR) (y:Y (n:=n) a b c):ℝ:=∑ i,colWeight t (y.1 i)
lemma dual_character {a b c n:ℕ} (h:n=a+b+c) (t:ThreeR) (y:Y (n:=n) a b c):
    weight t (dualY h y)= -weight t y:=by
  unfold weight;change (∑ i:Fin n,colWeight t (y.1 i.rev)ᶜ)=_
  simp_rw [dualWeight];rw [Finset.sum_neg_distrib]
  congr 1;exact Equiv.sum_comp (Fin.revPerm (n:=n)) (fun i=>colWeight t (y.1 i))
/-- This is the cubic Cartan moment of the actual finite character. -/
def cubic (n a b c:ℕ) (s t u:ThreeR):ℝ:=
  ∑ y:Y (n:=n) a b c,weight s y*weight t y*weight u y
theorem conjugate_cubic {a b c n:ℕ} (h:n=a+b+c) (s t u:ThreeR):
    cubic n c b a s t u= -cubic n a b c s t u:=by
  unfold cubic
  rw [←(dualY h).sum_comp (fun y:Y (n:=n) c b a=>weight s y*weight t y*weight u y)]
  simp_rw [dual_character];rw [←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro y _;ring
theorem real_zero {a b n:ℕ} (h:n=a+b+a) (s t u:ThreeR):cubic n a b a s t u=0:=by
  have h:=conjugate_cubic h s t u;linarith
def singleBox (i:Letter):Y (n:=1) 1 0 0:=
  ⟨fun _=>{i},fun k=>by fin_cases k;simp [cols],
   fun _ _ _ _=>le_rfl⟩
lemma single_bij:Function.Bijective singleBox:=by
  constructor
  · intro i j h;have e:=congrArg (fun y:Y (n:=1) 1 0 0=>y.1 0) h;simpa [singleBox] using e
  · intro y;have s:(y.1 0).card=1:=by rw [y.2.1];decide
    obtain ⟨j,e⟩:=Finset.card_eq_one.mp s
    exact ⟨j,Subtype.ext (by funext i;fin_cases i;exact e.symm)⟩
theorem actual_fund (s t u:ThreeR):cubic 1 1 0 0 s t u=mixed s t u/2:=by
  let E:=Equiv.ofBijective singleBox single_bij
  rw [cubic,←E.sum_comp (fun y:Y (n:=1) 1 0 0=>weight s y*weight t y*weight u y)]
  simpa [E,weight,colWeight,singleBox] using mixed_trace s t u
end AdS5CFT4.Protected.Cartan.KK
#print axioms AdS5CFT4.Protected.Cartan.KK.conjugate_cubic
#print axioms AdS5CFT4.Protected.Cartan.KK.actual_fund
