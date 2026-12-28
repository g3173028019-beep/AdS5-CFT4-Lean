import AdS5CFT4.Protected.GauginoMarkedFermionMeasure
import AdS5CFT4.Protected.GauginoMarkedPlanar
/-! The actual marked trace uses an ordered pair of Weyl creation
operators and the ordinary scalar matrix inventory of all other sites.
Every colour word's Gaussian-auxiliary embedding is proved equal to
that inventory with its two physical exterior markers. Thus the
three-colour Gaussian planar calculation is not being substituted
for fermionic statistics. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino.ThreeSpecies
open AdS5CFT4.Protected AdS5CFT4.Protected.Gaugino
open AdS4CFT3.M2AllRankTraceGram
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (EdgeColor wordExponent exponent_apply)
open Finset MeasureTheory Complex
open scoped Classical ComplexConjugate BigOperators
variable {n N:ℕ}
def colorIndex : EdgeColor N≃Fin (N*N):=finProdFinEquiv
def embedding(N:ℕ):(Fin 3×Fin (N*N))↪EdgeColor (3*N) where
 toFun p:=painted p.1 (colorIndex.symm p.2)
 inj' p q h:=by
   have H: p.1=q.1 ∧ colorIndex.symm p.2=colorIndex.symm q.2:=(painted_eq _ _ _ _).mp h
   exact Prod.ext H.1 (colorIndex.symm.injective H.2)
def scalarInv(r:Fin (n+1))(w:EdgeWord N (n+2)):Fin (N*N)→₀ℕ:=
 Finsupp.equivFunOnFinite.symm (fun c=>(univ.filter (fun i=>marked r i=0 ∧ colorIndex (w i)=c)).card)
def markerA(w:EdgeWord N (n+2)):Fin (N*N):=colorIndex (w 0)
def markerB(r:Fin (n+1))(w:EdgeWord N (n+2)):Fin (N*N):=colorIndex (w r.succ)
def paintWord(r:Fin (n+1))(w:EdgeWord N (n+2)):EdgeWord (3*N) (n+2):=fun i=>painted (marked r i) (w i)
lemma exponent_count {m:ℕ}(w:EdgeWord N m)(e:EdgeColor N):wordExponent w e=(univ.filter (fun i=>w i=e)).card:=by
 simp [exponent_apply,AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits.bag,List.count_ofFn]
lemma mark_count_A(r:Fin (n+1))(w:EdgeWord N (n+2))(c:Fin (N*N)):
 (univ.filter (fun i=>marked r i=1 ∧ colorIndex (w i)=c)).card=if c=markerA w then 1 else 0:=by
 simp_rw [marked_one]
 unfold markerA
 by_cases H:c=colorIndex (w 0)
 · rw [if_pos H]
   have E:univ.filter (fun i=>i=0 ∧ colorIndex (w i)=c)={0}:=by ext i;by_cases B:i=0 <;>simp [B,H]
   rw [E];simp
 · rw [if_neg H]
   have E:univ.filter (fun i=>i=0 ∧ colorIndex (w i)=c)=∅:=by ext i;simp;intro h;subst i;exact Ne.symm H
   rw [E];simp
lemma mark_count_B(r:Fin (n+1))(w:EdgeWord N (n+2))(c:Fin (N*N)):
 (univ.filter (fun i=>marked r i=2 ∧ colorIndex (w i)=c)).card=if c=markerB r w then 1 else 0:=by
 simp_rw [marked_two]
 unfold markerB
 by_cases H:c=colorIndex (w r.succ)
 · rw [if_pos H]
   have E:univ.filter (fun i=>i=r.succ ∧ colorIndex (w i)=c)={r.succ}:=by ext i;by_cases B:i=r.succ <;>simp [B,H]
   rw [E];simp
 · rw [if_neg H]
   have E:univ.filter (fun i=>i=r.succ ∧ colorIndex (w i)=c)=∅:=by ext i;simp;intro h;subst i;exact Ne.symm H
   rw [E];simp
lemma paint_count(r:Fin (n+1))(w:EdgeWord N (n+2))(f:Fin 3)(c:Fin (N*N)):
 wordExponent (paintWord r w) (embedding N (f,c))=(univ.filter (fun i=>marked r i=f ∧ colorIndex (w i)=c)).card:=by
 rw [exponent_count]
 apply congrArg Finset.card
 ext i
 simp only [mem_filter,mem_univ,true_and]
 change painted (marked r i) (w i)=painted f (colorIndex.symm c)↔marked r i=f ∧ colorIndex (w i)=c
 rw [painted_eq,Equiv.eq_symm_apply]
/-- All variables of an actual painted trace word belong to the same
three disjoint blocks as its physical boson-and-two-marker inventory. -/
theorem actual_word_inventory(r:Fin (n+1))(w:EdgeWord N (n+2)):
 wordExponent (paintWord r w)=
 (Marked.mixedInventory (scalarInv r w) (markerA w) (markerB r w)).embDomain (embedding N):=by
 apply Finsupp.ext;intro e
 by_cases H:e∈Set.range (embedding N)
 · obtain ⟨⟨f,c⟩,rfl⟩:=H
   rw [Finsupp.embDomain_apply_self,Marked.inventory_read,paint_count]
   fin_cases f
   · rfl
   · simpa using mark_count_A r w c
   · simpa using mark_count_B r w c
 · rw [exponent_count,Finsupp.embDomain_of_notMem_range _ _ _ H]
   have E:univ.filter (fun i=>paintWord r w i=e)=∅:=by
     ext i;simp;intro C;apply H
     refine ⟨(marked r i,colorIndex (w i)),?_⟩
     change painted (marked r i) (colorIndex.symm (colorIndex (w i)))=e
     simpa only [Equiv.symm_apply_apply,paintWord] using C
   rw [E];simp
/-- Original fermion/boson contraction of every finite colour word. -/
theorem word_actual_pair(r s:Fin (n+1))(w v:EdgeWord N (n+2)):
 Marked.mixedPair (scalarInv r w) (scalarInv s v) (markerA w) (markerB r w) (markerA v) (markerB s v)=
 (∫X,conj (Gaussian.wave (wordExponent (paintWord r w)) X)*
  Gaussian.wave (wordExponent (paintWord s v)) X ∂Gaussian.ensemble (EdgeColor (3*N))) • (1:F (N*N)):=by
 rw [Marked.mixed_embedded (embedding N),←actual_word_inventory,←actual_word_inventory]
end AdS5CFT4.Protected.Gaugino.ThreeSpecies
#print axioms AdS5CFT4.Protected.Gaugino.ThreeSpecies.actual_word_inventory
#print axioms AdS5CFT4.Protected.Gaugino.ThreeSpecies.word_actual_pair
