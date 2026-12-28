import AdS5CFT4.SUSY.FullMixedWordCut
/-! Literal two-annihilator cuts of any graded finite-color word,
with the second cut taken on the word left by the first, and
ordered recreation of two letters. No two derivatives land on
the same original occurrence. All Pauli/CCR constraints remain
in the actual mixed Bargmann/exterior state. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped Classical

def scaleCut {K L N : ℕ} (c : ℂ) (l : Cut K L N) : Cut K L N :=
  l.map (fun t=>(c*t.1,t.2))

def cutTwice {K L N : ℕ} (p q : MMode K L N) (w : Word K L N) : Cut K L N :=
  (wordCut p w).flatMap (fun t=>scaleCut t.1 (wordCut q t.2))

def insertPair {K L N : ℕ} (p q : MMode K L N) (l : Cut K L N) : Cut K L N :=
  l.map (fun t=>(t.1,p::q::t.2))

lemma cutState_append {K L N : ℕ} (a b : Cut K L N) :
    cutState (a++b)=cutState a+cutState b := by simp [cutState]

lemma cutState_scale {K L N : ℕ} (c : ℂ) (l : Cut K L N) :
    cutState (scaleCut c l)=c • cutState l := by
  induction l with
  | nil => simp [cutState,scaleCut]
  | cons t ts IH =>
    change (c*t.1) • wordState t.2 + cutState (scaleCut c ts) =
      c • (t.1 • wordState t.2+cutState ts)
    rw [IH,smul_add,smul_smul]

lemma cutState_bind {K L N : ℕ} (q : MMode K L N) (l : Cut K L N) :
  cutState (l.flatMap (fun t=>scaleCut t.1 (wordCut q t.2)))=remove q (cutState l) := by
  induction l with
  | nil => simp [cutState]
  | cons t ts IH =>
    change cutState (scaleCut t.1 (wordCut q t.2)++
      ts.flatMap (fun s=>scaleCut s.1 (wordCut q s.2))) =
      remove q (t.1 • wordState t.2+cutState ts)
    rw [cutState_append,cutState_scale,IH,←actual_word_cut,map_add,map_smul]

theorem actual_double_cut {K L N : ℕ} (p q : MMode K L N) (w : Word K L N) :
    remove q (remove p (wordState w))=cutState (cutTwice p q w) := by
  rw [actual_word_cut,cutTwice,cutState_bind]

lemma cutState_insertPair {K L N : ℕ} (p q : MMode K L N) (l : Cut K L N) :
    cutState (insertPair p q l)=create p (create q (cutState l)) := by
  induction l with
  | nil => simp [insertPair,cutState]
  | cons t ts IH =>
    change t.1 • wordState (p::q::t.2)+cutState (insertPair p q ts)=
      create p (create q (t.1 • wordState t.2+cutState ts))
    rw [IH,map_add,map_smul,map_add,map_smul]
    rfl

theorem actual_ordered_word {K L N : ℕ} (u v : Packet K L N) (w : Word K L N) :
    ordered u v (wordState w) =
      cutState (insertPair (first u) (second u) (cutTwice (first v) (second v) w)) := by
  change create (first u) (create (second u) (remove (second v) (remove (first v) (wordState w))))=_
  rw [actual_double_cut,cutState_insertPair]

lemma cutTwice_count {K L N : ℕ} (p q : MMode K L N) (w : Word K L N) :
    (cutTwice p q w).length=w.length*(w.length-1) := by
  rw [cutTwice,List.length_flatMap]
  have H(t : ℂ×Word K L N) (ht : t∈wordCut p w) :
      (scaleCut t.1 (wordCut q t.2)).length=w.length-1 := by
    simp only [scaleCut,List.length_map,wordCut_length]
    have E:=wordCut_output_length p w t ht
    omega
  rw [show (wordCut p w).map (fun t=>(scaleCut t.1 (wordCut q t.2)).length)=
      (wordCut p w).map (fun _=>w.length-1) from List.map_congr_left H]
  simp [List.map_const,wordCut_length,nsmul_eq_mul]

theorem actual_H_word {K L N : ℕ} (h : LPair K L→LPair K L→ℂ) (w : Word K L N) :
    H h (wordState w) =
      ∑ u : Packet K L N,∑ v : Packet K L N, coefficient h u v •
        cutState (insertPair (first u) (second u) (cutTwice (first v) (second v) w)) := by
  unfold H
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,actual_ordered_word]

#print axioms actual_ordered_word
#print axioms cutTwice_count
#print axioms actual_H_word
end AdS5CFT4.SUSY.FullMixed
