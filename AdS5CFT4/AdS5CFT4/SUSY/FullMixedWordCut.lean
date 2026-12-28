import AdS5CFT4.SUSY.FullMixedQuadraticFock
/-! Exact signed removal of a chosen letter from any actual
graded finite-color Fock word. The recursion is a finite sum over
all possible positions, with the literal oscillator delta and
Koszul prefix sign, not a distinct-word/planar assumption. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped Classical

abbrev Word (K L N : ℕ) := List (MMode K L N)
abbrev Cut (K L N : ℕ) := List (ℂ×Word K L N)

def wordState {K L N : ℕ} : Word K L N→Mix K L N
  | [] => vacuum K L N
  | p::ps => create p (wordState ps)

def wordCut {K L N : ℕ} (p : MMode K L N) : Word K L N→Cut K L N
  | [] => []
  | q::qs => (δ p q,qs)::((wordCut p qs).map (fun t=>(koszul p.1 q.1*t.1,q::t.2)))

def cutState {K L N : ℕ} (l : Cut K L N) : Mix K L N :=
  (l.map (fun t => t.1 • wordState t.2)).sum

lemma cut_cons {K L N : ℕ} (q : MMode K L N) (c : ℂ) (l : Cut K L N) :
    cutState (l.map (fun t=>(c*t.1,q::t.2))) =
      c • create q (cutState l) := by
  induction l with
  | nil => simp [cutState]
  | cons t ts IH =>
    simp only [cutState,List.map_cons,List.sum_cons] at ⊢
    rw [map_add,smul_add,map_smul,smul_smul]
    change _+cutState (ts.map (fun t=>(c*t.1,q::t.2))) = _+c • create q (cutState ts)
    rw [IH]
    rfl

lemma car_eval {K L N : ℕ} (p q : MMode K L N) (v : Mix K L N) :
    remove p (create q v) =
      δ p q • v+koszul p.1 q.1 • create q (remove p v) :=
  congrArg (fun A : Op K L N=>A v) (mode_CAR p q)

theorem actual_word_cut {K L N : ℕ} (p : MMode K L N) (w : Word K L N) :
    remove p (wordState w)=cutState (wordCut p w) := by
  induction w with
  | nil => simp only [wordState,wordCut,cutState,List.map_nil,List.sum_nil,remove_vac]
  | cons q qs IH =>
    change remove p (create q (wordState qs)) =
      δ p q • wordState qs + cutState ((wordCut p qs).map (fun t=>(koszul p.1 q.1*t.1,q::t.2)))
    rw [car_eval,IH,cut_cons]

lemma wordCut_length {K L N : ℕ} (p : MMode K L N) (w : Word K L N) :
    (wordCut p w).length=w.length := by
  induction w with
  | nil => rfl
  | cons q qs IH => simp [wordCut,IH]

lemma wordCut_output_length {K L N : ℕ} (p : MMode K L N) (w : Word K L N)
    (t : ℂ×Word K L N) (ht : t ∈ wordCut p w) :
    t.2.length+1=w.length := by
  induction w generalizing t with
  | nil => simp [wordCut] at ht
  | cons q qs IH =>
    simp only [wordCut,List.mem_cons,List.mem_map] at ht
    rcases ht with e|⟨s,hs,e⟩
    · subst t;rfl
    · subst t
      have E:=IH s hs
      simp [E]

/-- One cut at each literal ordered position, with the actual
delta and accumulated signed crossing of the preceding symbols. -/
lemma wordCut_append {K L N : ℕ} (p : MMode K L N) (u v : Word K L N) :
    wordCut p (u++v) =
      (wordCut p u).map (fun t=>(t.1,t.2++v)) ++
      (wordCut p v).map (fun t=>((u.map (fun q=>koszul p.1 q.1)).prod*t.1,u++t.2)) := by
  induction u with
  | nil => simp [wordCut]
  | cons q qs IH =>
    simp only [List.cons_append,wordCut,IH,List.map_append,List.map_cons,List.map_map,
      Function.comp_def,List.prod_cons,List.cons.injEq,List.append_assoc,mul_assoc]

#print axioms actual_word_cut
#print axioms wordCut_output_length
#print axioms wordCut_append
end AdS5CFT4.SUSY.FullMixed
