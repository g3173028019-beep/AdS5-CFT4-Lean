import AdS5CFT4.SUSY.WordQAdjacent
import AdS5CFT4.SUSY.WordQCyclicColor
/-! Simultaneous adjacent transposition of physical singleton
and finite-colour slots. Every ordered product of adjacent
transpositions is an actual colour-letter chain map, including
the ordered n−1 transpositions moving one endpoint around the
word. The quotient is by its linear image (T−1), not by all
finite-rank trace identities. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open BigOperators
lemma signSwitch_central_comm{n:ℕ}(p q j:Fin n):
 signSwitch p q*wordCentral j=wordCentral j*signSwitch p q:=by
 have OC:oddProj*central=central*oddProj:=by
  unfold oddProj
  apply LinearMap.ext;intro v
  simp only [LinearMap.smul_apply,Module.End.mul_apply,LinearMap.sub_apply,
   Module.End.one_apply,map_smul,map_sub]
  rw [central_parity]
 have K(i:Fin n):site i oddProj*wordCentral j=wordCentral j*site i oddProj:=by
  unfold wordCentral
  by_cases e:i=j
  · subst i;rw [site_comp_same,site_comp_same,OC]
  · exact site_comm_distinct i j e _ _
 let X:=wordCentral j
 let O:=site p oddProj
 let Y:=site q oddProj
 have OX:O*X=X*O:=K p
 have YX:Y*X=X*Y:=K q
 change (1-2*(O*Y))*X=X*(1-2*(O*Y))
 calc
  _=X-2*O*(Y*X):=by simp only [two_mul,sub_mul,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=X-2*(O*X)*Y:=by rw [YX];simp only [two_mul,sub_mul,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
  _=_:=by rw [OX];simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,one_mul,mul_one] <;> abel
lemma gradedSwap_central{n:ℕ}(p q j:Fin n):
 wordCentral j*gradedWordSwap p q=
 gradedWordSwap p q*wordCentral ((Equiv.swap p q).symm j):=by
 unfold gradedWordSwap
 let k:Fin n:=(Equiv.swap p q).symm j
 have E:plainWordPerm (Equiv.swap p q)*wordCentral k=
   wordCentral j*plainWordPerm (Equiv.swap p q):=by
  unfold wordCentral;rw [perm_site,Equiv.apply_symm_apply]
 rw [←mul_assoc,←E,mul_assoc,←signSwitch_central_comm p q k,mul_assoc]
def coloredAdjacent{n N:ℕ}(p q:Fin n):WCOp n N:=
 colorLetterPerm (Equiv.swap p q) (gradedWordSwap p q)
theorem coloredAdjacent_comm_q{n N:ℕ}(p q:Fin n)(near:∀ k:Fin n,k < q ↔ k < p ∨ k=p):
 wordLift N (wordQ n)*coloredAdjacent p q=coloredAdjacent p q*wordLift N (wordQ n):=
 colorLetterPerm_comm _ _ _ (actual_adjacent_q p q near).symm
theorem coloredAdjacent_comm_s{n N:ℕ}(p q:Fin n)(near:∀ k:Fin n,k < q ↔ k < p ∨ k=p):
 wordLift N (wordS n)*coloredAdjacent p q=coloredAdjacent p q*wordLift N (wordS n):=
 colorLetterPerm_comm _ _ _ (actual_adjacent_s p q near).symm
theorem coloredAdjacent_comm_proj{n N:ℕ}(p q:Fin n)(near:∀ k:Fin n,k < q ↔ k < p ∨ k=p):
 wordLift N (wordProj n)*coloredAdjacent p q=coloredAdjacent p q*wordLift N (wordProj n):=
 colorLetterPerm_comm _ _ _ (wordDiag_comm _ _ (actual_adjacent_h p q near)).symm
theorem coloredAdjacent_comm_inv{n N:ℕ}(p q:Fin n)(near:∀ k:Fin n,k < q ↔ k < p ∨ k=p):
 wordLift N (wordInv n)*coloredAdjacent p q=coloredAdjacent p q*wordLift N (wordInv n):=
 colorLetterPerm_comm _ _ _ (wordDiag_comm _ _ (actual_adjacent_h p q near)).symm
theorem coloredAdjacent_physical{n N:ℕ}(p q:Fin n)(G:Set (Units (ColorMat N)))
 (v:ColoredWord n N)(hv:wordGaugePhysical G v):wordGaugePhysical G (coloredAdjacent p q v):=
 colorLetterPerm_preserve_physical _ _ (gradedSwap_central p q) G v hv

def actualWordCycle(m N:ℕ):WCOp (m+1) N:=
 (List.ofFn (fun j:Fin m=>coloredAdjacent (N:=N) j.castSucc j.succ)).prod
lemma adjacent_cut{m:ℕ}(j:Fin m)(k:Fin (m+1)):
 k < j.succ ↔ k < j.castSucc ∨ k=j.castSucc:=by
 have e:k=j.castSucc ↔ k.val=j.val:=by
  constructor
  · intro h;subst k;rfl
  · intro h;apply Fin.ext;exact h
 rw [e]
 change k.val < j.val+1 ↔ k.val < j.val ∨ k.val=j.val
 omega
lemma wordCycle_comm{m N:ℕ}(A:WCOp (m+1) N)
 (H:∀j:Fin m,A*coloredAdjacent (N:=N) j.castSucc j.succ=
   coloredAdjacent (N:=N) j.castSucc j.succ*A):
 A*actualWordCycle m N=actualWordCycle m N*A:=by
 unfold actualWordCycle
 have step (l:List (WCOp (m+1) N)) (J:∀x∈l,A*x=x*A): A*l.prod=l.prod*A:=by
  induction l with
  | nil=>simp
  | cons x l ih=>
   simp only [List.prod_cons]
   have K:=ih (fun y hy=>J y (by simp [hy]))
   calc
    _=(A*x)*l.prod:=by rw [mul_assoc]
    _=x*(A*l.prod):=by rw [J _ (by simp),mul_assoc]
    _=_:=by rw [K,mul_assoc]
 apply step
 intro x hx
 rcases List.mem_ofFn.mp hx with ⟨j,rfl⟩
 exact H j
theorem actual_cycle_harmonic{m N:ℕ}(v:ColoredWord (m+1) N)
 (hv:wordLift N (wordQ (m+1)) v∈wordCyclicRel (actualWordCycle m N)):
 wordLift N (wordH (m+1)) (wordLift N (wordProj (m+1)) v)=0 ∧
 wordLift N (wordQ (m+1)) (wordLift N (wordProj (m+1)) v)=0 ∧
 v-wordLift N (wordProj (m+1)) v-wordLift N (wordQ (m+1))
   (wordLift N (wordS (m+1)) (wordLift N (wordInv (m+1)) v))∈wordCyclicRel (actualWordCycle m N):=
 word_cyclic_closed_harmonic _ (wordCycle_comm _ (fun j=>coloredAdjacent_comm_s _ _ (adjacent_cut j)))
   (wordCycle_comm _ (fun j=>coloredAdjacent_comm_inv _ _ (adjacent_cut j))) v hv
#print axioms gradedSwap_central
#print axioms coloredAdjacent_physical
#print axioms actual_cycle_harmonic
end AdS5CFT4.SUSY.Singleton.IndexDifferential
