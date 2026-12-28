import AdS5CFT4.Protected.TwistTwoFiniteUnsignedStep
import AdS5CFT4.Protected.TwistTwoFiniteSigned
import AdS5CFT4.Protected.TwistTwoFinitePhysicalWeight
/-! Complete all-even-spin finite one-loop OPE readout. The
physical box finite source, independent tree coefficients, and
actual derivative of the conformal block weights are combined
with the two independently checked finite telescoping sums.
The closed harmonic ratio is forced by the measured source,
rather than supplied as a literature formula. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Finset

lemma twice_even_finite(m:ℕ):
 2*(∑j∈range (m+1),if Even j then finiteAtom m j else 0)=
 (∑j∈range (m+1),finiteAtom m j)+(∑j∈range (m+1),(-1:ℝ)^j*finiteAtom m j):=by
 rw [mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro j _
 by_cases H:Even j
 · rw [if_pos H,H.neg_one_pow,one_mul]
   ring
 · have J:Odd j:=Nat.not_even_iff_odd.mp H
   rw [if_neg H,J.neg_one_pow]
   ring

lemma harmonic2_predecessor(m:ℕ)(hm:0 < m):
 harmonic2 m-1/(m:ℝ)^2=harmonic2 (m-1):=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
 rw [harmonic2_next]
 push_cast
 ring_nf

theorem projected_even_atom(m:ℕ)(hm:0 < m):
 2*(∑j∈range (m+1),if Even j then finiteAtom m j else 0)=harmonic2 (m-1):=by
 rw [twice_even_finite,actual_unsigned_finite,actual_signed_finite m hm]
 rw [show (-1:ℝ)/(m:ℝ)^2= -(1/(m:ℝ)^2) by ring,←sub_eq_add_neg,harmonic2_predecessor m hm]

lemma physical_finite_source_harmonic(m:ℕ):
 measuredFinite m= -2*harmonic2 (m-1):=by
 unfold measuredFinite
 by_cases H:m < 2
 · rw [if_pos H,show m-1=0 by omega]
   simp [harmonic2]
 · rw [if_neg H]
   unfold sourceMoment harmonic2
   rw [show m-2+1=m-1 by omega]
   simp only [coeff,if_true]
   rw [mul_sum,←sum_neg_distrib]
   apply sum_congr rfl;intro i _
   ring

theorem true_finite_all_rows(m:ℕ):
 finiteRow (fun r=>predictedRatio (2*r)) m=measuredFinite m:=by
 rw [physical_trial_even_projection,physical_finite_source_harmonic]
 by_cases hm:m=0
 · subst m
   simp [finiteAtom,harmonic1,harmonic2]
 · have H:=projected_even_atom m (Nat.pos_of_ne_zero hm)
   linarith

/-- In the true selected leading-twist sector the measured finite
source is matched at every even degree. The actual triangular
diagonal is nonzero, so all physical relative unit-OPE slopes
are this unique sequence. Odd degrees also match independently. -/
theorem actual_closed_finite_ratio(b:ℕ→ℝ)
 (H:∀m,finiteRow b (2*m)=measuredFinite (2*m))(r:ℕ):
 b r=2*harmonic1 (2*r)*(harmonic1 (2*r)-harmonic1 (4*r))-harmonic2 (2*r):=by
 have E:=every_even_spin_unique b (fun r=>predictedRatio (2*r))
   (fun m=>(H m).trans (true_finite_all_rows (2*m)).symm)
 rw [congrFun E r]
 unfold predictedRatio
 rw [show 2*(2*r)=4*r by omega]

#print axioms true_finite_all_rows
#print axioms actual_closed_finite_ratio
end AdS5CFT4.Protected.HighSpin.FiniteOPE
