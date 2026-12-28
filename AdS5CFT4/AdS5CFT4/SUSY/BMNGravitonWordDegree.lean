import AdS5CFT4.SUSY.BMNCohomologyWordRead
/-! Actual scalar and exterior coefficient readouts distinguish literal
letter counts. No independence of exterior words is assumed. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology

lemma removal_size (l:List Slot) (r:Removal) (hr:r∈removals l):
    r.rest.length+1=l.length:=by
  induction l generalizing r with
  | nil=>simp [removals] at hr
  | cons a l ih=>
    simp only [removals,List.mem_cons,List.mem_map] at hr
    rcases hr with h|⟨s,hs,h⟩
    · subst r; rfl
    · subst r; simp only [List.length_cons]; have h:=ih s hs; omega

lemma pairing_degree (l w:List Slot) (h:l.length≠w.length):
    pairing l w=0:=by
  induction l generalizing w with
  | nil=>cases w <;>simp_all [pairing]
  | cons j l ih=>
    rw [pairing]
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨r,hr,rfl⟩:=hx
    have hr' := removal_size w r hr
    have H:l.length≠r.rest.length:=by
      simp only [List.length_cons] at h
      omega
    simp [ih _ H]

lemma pows_degree (l:List Slot): (∑j:Label,pows l j)=l.length:=by
  induction l with
  | nil=>simp [pows]
  | cons j l ih=>
    simp only [pows,Finsupp.add_apply,Finset.sum_add_distrib,ih,List.length_cons]
    simp [Finsupp.single_apply,Nat.add_comm]

theorem wordValue_degree (w t:WTerm)
    (h:w.bos.length≠t.bos.length ∨ w.odd.length≠t.odd.length):
    wordValue w t=0:=by
  unfold wordValue
  split
  next H=>
    have b:w.bos.length=t.bos.length:=by
      simpa only [pows_degree] using congrArg (fun m:Label→₀ℕ=>∑j:Label,m j) H
    have o:w.odd.length≠t.odd.length:=h.resolve_left (fun hne=>hne b)
    rw [pairing_degree _ _ o,mul_zero]
  next=>rfl

#print axioms wordValue_degree
end AdS5CFT4.SUSY.BMNCohomology
