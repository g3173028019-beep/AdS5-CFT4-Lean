import AdS5CFT4.Perturbative.ColorDerivative

/-! # Exact one-loop action on arbitrary cyclic words in two independent adjoint matrices

The two derivatives here act on the *same* coordinate variables at every
occurrence in the word. A combinatorial cut carries its multiplicity even
when two marked slots yield equal lists. -/
namespace AdS5CFT4.Perturbative
open Matrix
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

abbrev Word := List Bool
abbrev Cut := Word × Word

/-- Ordered decompositions u [f] v; occurrences, not distinct values. -/
def cuts (f : Bool) : Word → List Cut
  | [] => []
  | x :: w =>
    (if x = f then [([],w)] else []) ++ ((cuts f w).map fun c => (x :: c.1, c.2))

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
noncomputable def word : Word → Mat ι (Pol ι R)
  | [] => 1
  | f :: w => letter f * word w
noncomputable def obs (w : Word) : Pol ι R := (word w : Mat ι (Pol ι R)).trace

@[simp] theorem word_append (u v : Word) :
    (word (u ++ v) : Mat ι (Pol ι R)) = word u * word v := by
  induction u with
  | nil => simp [word]
  | cons f u ih => simp only [List.cons_append, word, ih, Matrix.mul_assoc]

theorem obs_rotate (u v : Word) : (obs (u++v) : Pol ι R) = obs (v++u) := by
  simp only [obs, word_append, Matrix.trace_mul_comm (word u) (word v)]

@[simp] theorem mpart_one (f : Bool) (i j : ι) :
    mpart f i j (1 : Mat ι (Pol ι R)) = 0 := by
  apply Matrix.ext
  intro a b
  by_cases h : a=b <;> simp [mpart,part,Matrix.one_apply,h]

/-- Differentiating an open word hits each slot of the specified flavor once. -/
theorem mpart_word (f : Bool) (i j : ι) (w : Word) :
    mpart f i j (word w : Mat ι (Pol ι R)) =
      ((cuts f w).map fun c => word c.1 * Matrix.single j i 1 * word c.2).sum := by
  induction w with
  | nil => simp [word, cuts]
  | cons x w ih =>
    have lift (l : List Cut) :
        ((l.map fun c : Cut => (x::c.1,c.2)).map
          (fun c : Cut => (word c.1 : Mat ι (Pol ι R)) * Matrix.single j i 1 * word c.2)).sum =
        letter x * (l.map (fun c => word c.1 * Matrix.single j i 1 * word c.2)).sum := by
      induction l with
      | nil => simp
      | cons c l h =>
        simp only [List.map_cons, List.sum_cons, word, Matrix.mul_assoc, mul_add] at h ⊢
        rw [h]
    simp only [cuts, word, mpart_mul, ih, List.map_append, List.sum_append, lift]
    by_cases h : x=f
    · subst x
      simp [word]
    · simp [h, mpart_other f x h]

theorem tr_list {α : Type*} (l : List α) (M : α → Mat ι R) :
    ((l.map M).sum).trace = (l.map fun a => (M a).trace).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem entry_list {α : Type*} (l : List α) (M : α → Mat ι R) (a b : ι) :
    (l.map M).sum a b = (l.map fun c => M c a b).sum := by
  induction l with
  | nil => simp
  | cons c l ih => simp [Matrix.add_apply,ih]

theorem trace_sandwich (A B : Mat ι R) (i j : ι) :
    (A * Matrix.single j i 1 * B).trace = (B*A) i j := by
  rw [Matrix.trace_mul_comm, ←Matrix.mul_assoc, Matrix.trace_mul_comm, unit_trace, one_mul]

/-- A scalar first derivative really opens the trace at the chosen slot. -/
theorem part_obs (f : Bool) (i j : ι) (w : Word) :
    part f i j (obs w : Pol ι R) =
      ((cuts f w).map fun c => (word (c.2++c.1) : Mat ι (Pol ι R)) i j).sum := by
  simp only [obs, part_trace, mpart_word, tr_list, trace_sandwich, word_append]

theorem sandwich_entry (A B : Mat ι R) (a b i j : ι) :
    ((A * (Matrix.single j i (1 : R) : Mat ι R) * B : Mat ι R)) a b = A a j * B i b := by
  simp [Matrix.mul_apply, Matrix.single_apply, Finset.sum_mul, Finset.mul_sum, ite_and]

theorem part_word_entry (f : Bool) (i j a b : ι) (w : Word) :
    part f i j ((word w : Mat ι (Pol ι R)) a b) =
      ((cuts f w).map fun c => (word c.1 : Mat ι (Pol ι R)) a j * word c.2 i b).sum := by
  change mpart f i j (word w) a b = _
  rw [mpart_word, entry_list]
  simp only [sandwich_entry]

theorem part_list {α : Type*} (l : List α) (F : α → Pol ι R) (f : Bool) (i j : ι) :
    part f i j (l.map F).sum = (l.map fun x => part f i j (F x)).sum := by
  induction l with
  | nil => simp [part]
  | cons x l h =>
    simp only [List.map_cons, List.sum_cons, part, map_add] at h ⊢
    rw [h]

theorem sum_list_swap {α : Type*} (l : List α) (F : α → ι → R) :
    (∑ j, (l.map fun x => F x j).sum) = (l.map fun x => ∑ j, F x j).sum := by
  induction l with
  | nil => simp
  | cons c l h => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib,h]

/-- One ordered contraction. The trace of the empty prefix is the color loop N;
a nonempty prefix is an additional trace, not a factor N. -/
noncomputable def orderedCuts (first second : Bool) (w : Word) : Mat ι (Pol ι R) :=
  ((cuts first w).map fun c =>
    ((cuts second (c.2++c.1)).map fun d =>
      (obs d.1 : Pol ι R) • (word d.2 : Mat ι (Pol ι R))).sum).sum

theorem orderedCuts_entries (first second : Bool) (w : Word) (i k : ι) :
    (∑ j, part second i j (part first j k (obs w : Pol ι R))) =
      (orderedCuts first second w : Mat ι (Pol ι R)) i k := by
  simp only [part_obs, part_list, part_word_entry, sum_list_swap, ←Finset.sum_mul]
  simp only [orderedCuts, entry_list, Matrix.smul_apply, smul_eq_mul, obs, Matrix.trace, Matrix.diag_apply]

theorem derivativeComm_word (w : Word) :
    derivativeComm (obs w : Pol ι R) =
      orderedCuts true false w - orderedCuts false true w := by
  apply Matrix.ext
  intro i k
  simp only [derivativeComm, Finset.sum_sub_distrib, orderedCuts_entries, Matrix.sub_apply]

/-- Exact finite-rank one-loop action (arbitrary trace length, all separations). -/
theorem oneLoop_word (w : Word) :
    oneLoop (obs w : Pol ι R) =
      (comm (letter false) (letter true) * (orderedCuts false true w : Mat ι (Pol ι R))).trace -
      (comm (letter false) (letter true) * (orderedCuts true false w : Mat ι (Pol ι R))).trace := by
  rw [oneLoop, derivativeComm_word, mul_sub, Matrix.trace_sub, neg_sub]

end AdS5CFT4.Perturbative

#print axioms AdS5CFT4.Perturbative.oneLoop_word
