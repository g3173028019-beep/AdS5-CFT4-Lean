import AdS5CFT4.SUSY.FullMixedDoubleCut
import Mathlib.Algebra.BigOperators.Fin
/-! Explicit position-indexed normal-order contraction. This
identifies the recursive cut enumeration with each literal
occurrence and its exact prefix Koszul phase. The two-cut
formula indexes the second hit in the remaining word. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

def prefixSign {K L N : ℕ} (a : Label K L) (w : Word K L N) (i : ℕ) : ℂ :=
  ((w.take i).map (fun p=>koszul a p.1)).prod

def positionCut {K L N : ℕ} (p : MMode K L N) (w : Word K L N)
    (i : Fin w.length) : ℂ×Word K L N :=
  (prefixSign p.1 w i.val*δ p (w.get i), w.eraseIdx i.val)

lemma positionCut_zero {K L N : ℕ} (p q : MMode K L N) (w : Word K L N) :
    positionCut p (q::w) 0=(δ p q,w) := by
  simp [positionCut,prefixSign]

lemma positionCut_succ {K L N : ℕ} (p q : MMode K L N) (w : Word K L N) (i : Fin w.length) :
    positionCut p (q::w) i.succ=
      (koszul p.1 q.1*(positionCut p w i).1,q::(positionCut p w i).2) := by
  simp [positionCut,prefixSign,List.take_succ_cons,mul_assoc]

theorem literal_wordCut {K L N : ℕ} (p : MMode K L N) (w : Word K L N) :
    wordCut p w=List.ofFn (positionCut p w) := by
  induction w with
  | nil => simp [wordCut]
  | cons q w IH =>
    rw [wordCut,IH,List.ofFn_succ,positionCut_zero]
    congr 1
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact (positionCut_succ p q w i).symm

theorem actual_remove_positions {K L N : ℕ} (p : MMode K L N) (w : Word K L N) :
    remove p (wordState w)=∑ i:Fin w.length,
      (prefixSign p.1 w i.val*δ p (w.get i)) • wordState (w.eraseIdx i.val) := by
  rw [actual_word_cut,literal_wordCut]
  unfold cutState
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

theorem actual_double_positions {K L N : ℕ} (p q : MMode K L N) (w : Word K L N) :
    remove q (remove p (wordState w))=∑ i:Fin w.length,∑ j:Fin (w.eraseIdx i.val).length,
      (prefixSign p.1 w i.val*δ p (w.get i)*
       (prefixSign q.1 (w.eraseIdx i.val) j.val*δ q ((w.eraseIdx i.val).get j))) •
        wordState ((w.eraseIdx i.val).eraseIdx j.val) := by
  rw [actual_remove_positions,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,actual_remove_positions,smul_sum]
  simp only [smul_smul]

#print axioms literal_wordCut
#print axioms actual_remove_positions
#print axioms actual_double_positions
end AdS5CFT4.SUSY.FullMixed
