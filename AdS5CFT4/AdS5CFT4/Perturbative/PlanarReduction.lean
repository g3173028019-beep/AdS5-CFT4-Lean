import AdS5CFT4.Perturbative.TraceWord

/-! # Nearest-neighbor planar part and exact finite-rank remainder

The decomposition here is by color topology in the actual differential operator,
not a numerical asymptotic statement about matrices of growing size. A trace
of the identity (an empty index loop) supplies exactly the rank. Nonempty cuts
remain genuine products of traces. The physical normalization multiplies both
sides by gYM²/(8π²). -/

namespace AdS5CFT4.Perturbative
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Difference of the two possible orders of the output pair. -/
noncomputable def outSign (w : Word) : Pol ι R :=
  obs (false::true::w) - obs (true::false::w)

theorem tr_comm_word (w : Word) :
    (comm (letter false) (letter true) * (word w : Mat ι (Pol ι R))).trace =
      outSign w := by
  simp only [comm, sub_mul, Matrix.trace_sub, outSign, obs, word, Matrix.mul_assoc]

theorem tr_left_list {α : Type*} (l : List α) (F : α → Mat ι R) (A : Mat ι R) :
    (A * (l.map F).sum).trace = (l.map fun x => (A*F x).trace).sum := by
  induction l with
  | nil => simp
  | cons x l h => simp [mul_add,h]

/-- General weighted sum over the second cut, with first marked position fixed. -/
noncomputable def channel (first second : Bool) (w : Word) (weight : Word → Pol ι R) : Pol ι R :=
  ((cuts first w).map fun c =>
    ((cuts second (c.2++c.1)).map fun d => weight d.1 * outSign d.2).sum).sum

theorem trace_ordered_channel (f g : Bool) (w : Word) :
    (comm (letter false) (letter true) * (orderedCuts f g w : Mat ι (Pol ι R))).trace =
      channel f g w obs := by
  simp only [orderedCuts, tr_left_list, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    tr_comm_word, channel]

theorem oneLoop_channels (w : Word) :
    oneLoop (obs w : Pol ι R) = channel false true w obs - channel true false w obs := by
  rw [oneLoop_word, trace_ordered_channel, trace_ordered_channel]

/-- A rooted cyclic bond, counted only if the next letter has flavor g. -/
noncomputable def nextBond (g : Bool) : Word → Pol ι R
  | [] => 0
  | a::v => if a=g then outSign v else 0

noncomputable def bonds (f g : Bool) (w : Word) : Pol ι R :=
  ((cuts f w).map fun c => nextBond g (c.2++c.1)).sum

/-- `planarH` is the sum of (1-P) over the neighboring letters of the actual cyclic
trace. Equal neighboring flavors contribute zero. A Z-X bond has the opposite
orientation to an X-Z bond. -/
noncomputable def planarH (w : Word) : Pol ι R := bonds false true w - bonds true false w

/-- Cut across a nonempty prefix; the resulting genuine trace is not replaced by N. -/
noncomputable def nonemptyTrace (l : Word) : Pol ι R := if l=[] then 0 else obs l
noncomputable def nonplanar (w : Word) : Pol ι R :=
  channel false true w nonemptyTrace - channel true false w nonemptyTrace

theorem cut_head (g : Bool) (w : Word) :
    ((cuts g w).map fun d =>
      (if d.1=[] then (outSign d.2 : Pol ι R) else 0)).sum = nextBond g w := by
  cases w with
  | nil => simp [cuts, nextBond]
  | cons x v =>
    have h (l : List Cut) :
        ((l.map fun d : Cut => (x::d.1,d.2)).map
          fun d : Cut => if d.1=[] then (outSign d.2 : Pol ι R) else 0).sum = 0 := by
      induction l with
      | nil => simp
      | cons d l ih => simp [-List.map_map,ih]
    by_cases hx : x=g
    · subst x
      simp [-List.map_map,cuts,nextBond,List.sum_append,h]
    · simp [-List.map_map,cuts,nextBond,hx,List.sum_append,h]

theorem local_channel_split (g : Bool) (w : Word) :
    ((cuts g w).map fun d => (obs d.1 : Pol ι R)*outSign d.2).sum =
      (Fintype.card ι : Pol ι R) * nextBond g w +
      ((cuts g w).map fun d => (nonemptyTrace d.1 : Pol ι R)*outSign d.2).sum := by
  rw [←cut_head, ←List.sum_map_mul_left, ←List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  by_cases h : d.1 = []
  · simp [h, obs, word, nonemptyTrace]
  · simp [h, nonemptyTrace]

theorem channel_split (f g : Bool) (w : Word) :
    channel f g w (obs : Word → Pol ι R) =
      (Fintype.card ι : Pol ι R) * bonds f g w + channel f g w nonemptyTrace := by
  simp only [channel, local_channel_split, List.sum_map_add, List.sum_map_mul_left, bonds]

/-- Exact operator decomposition for every cyclic trace word and finite color rank.
In 't Hooft normalization the nonempty-cut term carries an explicit 1/N relative
to the neighbor operator before any finite-N trace identities. -/
theorem planar_and_nonplanar (w : Word) :
    oneLoop (obs w : Pol ι R) = (Fintype.card ι : Pol ι R) * planarH w + nonplanar w := by
  rw [oneLoop_channels, channel_split, channel_split]
  unfold planarH nonplanar
  ring

end AdS5CFT4.Perturbative
#print axioms AdS5CFT4.Perturbative.planar_and_nonplanar
