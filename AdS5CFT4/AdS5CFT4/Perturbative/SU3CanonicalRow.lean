import AdS5CFT4.Perturbative.SU3WordRow

/-! True cyclic chain row in arbitrary canonical two-impurity
word coordinates. Both exterior vacuum blocks are nonempty
at the evaluated row, so the periodic seam vanishes; shifted
terms are allowed to reach the seam. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU3Chain

theorem zero_last(n:ℕ):zeros (n+1)=zeros n++[0]:=by
  rw [zeros_append]
  rfl

theorem twoWord_outer(l g r:ℕ)(a b:Flavor):
    twoWord (l+1) g (r+1) a b=0::(twoWord l g r a b++[0]):=by
  rw [twoWord_append_tail]
  simp only [twoWord,zeros_succ,List.cons_append]

theorem canonical_open(l g r:ℕ)(a b:Flavor)(f:Word→ℂ):
    closedRow (twoWord (l+1) g (r+1) a b) f=
      openRow (twoWord (l+1) g (r+1) a b) f:=by
  rw [twoWord_outer]
  exact closed_open_vacuum (twoWord l g r a b) f

theorem canonical_separated(l g r:ℕ)(a b:Flavor)(f:Word→ℂ):
    closedRow (twoWord (l+1) (g+1) (r+1) a b) f=
      4*f (twoWord (l+1) (g+1) (r+1) a b)
      -f (twoWord l (g+2) (r+1) a b)
      -f (twoWord (l+2) g (r+1) a b)
      -f (twoWord (l+1) g (r+2) a b)
      -f (twoWord (l+1) (g+2) r a b):=by
  rw [canonical_open]
  have H:twoWord (l+1) (g+1) (r+1) a b=
      zeros l++0::a::(zeros (g+1)++b::0::zeros r):=by
    unfold twoWord
    rw [zero_last l,zeros_succ r]
    simp only [List.append_assoc,List.singleton_append,List.cons_append,zeros,List.replicate_zero,List.nil_append]
  rw [H,row_prefix]
  rw [←List.cons_append,←List.cons_append,row_separated_inner]
  simp only [twoWord,zeros_succ,List.cons_append,zero_commute]
  simp only [List.append_assoc,List.cons_append]

theorem canonical_contact(l r:ℕ)(a b:Flavor)(f:Word→ℂ):
    closedRow (twoWord (l+1) 0 (r+1) a b) f=
      3*f (twoWord (l+1) 0 (r+1) a b)
      -f (twoWord l 1 (r+1) a b)
      -f (twoWord (l+1) 0 (r+1) b a)
      -f (twoWord (l+1) 1 r a b):=by
  rw [canonical_open]
  have H(a b:Flavor):twoWord (l+1) 0 (r+1) a b=
      zeros l++(0::a::b::0::zeros r):=by
    unfold twoWord
    rw [zero_last l,zeros_succ r]
    simp only [List.append_assoc,List.singleton_append,List.cons_append,zeros,List.replicate_zero,List.nil_append]
  rw [H,row_prefix,row_contact_inner,H]
  simp only [twoWord,zeros_succ,List.cons_append,zero_commute]
  simp [zeros]

#print axioms canonical_separated
#print axioms canonical_contact
end AdS5CFT4.Perturbative.SU3Chain
