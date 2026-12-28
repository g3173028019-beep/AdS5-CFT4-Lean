import AdS5CFT4.Moduli.CoulombRegulatedClifford
/-! Positive Weyl trace of genuine 10d Euclidean bivectors. The unused
Clifford direction gives an internal even conjugation; thus no
full-Dirac trace is incorrectly substituted for a chiral one. -/
noncomputable section
open Matrix BigOperators AdS5CFT4.SUSY.IIBSpin
namespace AdS5CFT4.Moduli.RegulatedW
def δ(i j:I10):ℂ:=if i=j then 1 else 0
lemma spare(i j k l:I10):∃ b:I10,b≠i∧b≠j∧b≠k∧b≠l:=by
 classical
 by_contra hn
 have H:(Finset.univ:Finset I10)⊆{i,j,k,l}:=by
  intro b _
  simpa only [Finset.mem_insert,Finset.mem_singleton] using
   (by push_neg at hn; by_cases hi:b=i; exact Or.inl hi; by_cases hj:b=j; exact Or.inr (Or.inl hj); by_cases hk:b=k; exact Or.inr (Or.inr (Or.inl hk)); exact Or.inr (Or.inr (Or.inr (hn b hi hj hk))) : b=i∨b=j∨b=k∨b=l)
 have A:=Finset.card_le_card H
 have B:=Finset.card_insert_le i ({j,k,l}:Finset I10)
 have C:=Finset.card_insert_le j ({k,l}:Finset I10)
 have D:=Finset.card_insert_le k ({l}:Finset I10)
 simp at A D
 norm_num [Fintype.card_sum] at A
 omega
lemma trace_identity:(1:M16).trace=16:=by
 rw [Matrix.trace_one]
 norm_num [S16,AdS5CFT4.SUSY.SchurKK.Spin]
lemma trace_anti_zero(A B:M16)(h:B*B= -1)(ha:B*A= -(A*B)):A.trace=0:=by
 have H:B*A*B=A:=by rw [ha,neg_mul,mul_assoc,h,mul_neg,mul_one,neg_neg]
 have Q:(B*A*B).trace= -A.trace:=by
  rw [←Matrix.trace_mul_cycle A B B,mul_assoc,h,mul_neg,mul_one,Matrix.trace_neg]
 rw [H] at Q
 linear_combination Q/2
lemma plus_pair_trace_ne{i j:I10}(h:i≠j):(plusPair i j).trace=0:=by
 obtain ⟨b,bi,bj,_,_⟩:=spare i j i j
 apply trace_anti_zero _ (plusPair i b) (plus_square bi.symm)
 rw [plus_pair_move bi.symm i j]
 simp [legSign,h.symm,bj.symm]
lemma plus_pair_trace(i j:I10):(plusPair i j).trace=16*δ i j:=by
 by_cases h:i=j
 · subst j;rw [plus_same,trace_identity];simp [δ]
 · rw [plus_pair_trace_ne h];simp [δ,h]
lemma pair_flip_outside {a b i j:I10}(ab:a≠b)(ai:a=i∨a=j)(ij:i≠j)(bi:b≠i)(bj:b≠j):
 plusPair a b*plusPair i j= -(plusPair i j*plusPair a b):=by
 rw [plus_pair_move ab i j]
 rcases ai with h|h <;>subst a <;>simp [legSign,ij,(Ne.symm ij),bi.symm,bj.symm]
lemma pair_move_outside {a b k l:I10}(ab:a≠b)(ka:k≠a)(la:l≠a)(kb:k≠b)(lb:l≠b):
 plusPair a b*plusPair k l=plusPair k l*plusPair a b:=by
 rw [plus_pair_move ab k l]
 simp [legSign,ka,la,kb,lb]
lemma trace_four_zero_of_outside {i j k l a:I10}(ij:i≠j)
 (ai:a=i∨a=j)(ka:k≠a)(la:l≠a):
 (plusPair i j*plusPair k l).trace=0:=by
 obtain ⟨b,bi,bj,bk,bl⟩:=spare i j k l
 have ab:a≠b:=by rcases ai with h|h <;>subst a <;>first | exact bi.symm | exact bj.symm
   -- inequalities above are in the opposite orientation
 apply trace_anti_zero _ (plusPair a b) (plus_square ab)
 calc
  _=(plusPair a b*plusPair i j)*plusPair k l:=by noncomm_ring
  _= -(plusPair i j*plusPair a b)*plusPair k l:=by rw [pair_flip_outside ab ai ij bi bj]
  _= -(plusPair i j*(plusPair a b*plusPair k l)):=by noncomm_ring
  _= -(plusPair i j*(plusPair k l*plusPair a b)):=by rw [pair_move_outside ab ka la bk.symm bl.symm]
  _=_:=by noncomm_ring
theorem true_chiral_four(i j k l:I10):
 (plusPair i j*plusPair k l).trace=
 16*(δ i j*δ k l-δ i k*δ j l+δ i l*δ j k):=by
 by_cases ij:i=j
 · subst j;rw [plus_same,one_mul,plus_pair_trace];simp only [δ,ite_true,one_mul];ring
 by_cases kl:k=l
 · subst l;rw [plus_same,mul_one,plus_pair_trace];simp only [δ,ite_true,mul_one];ring
 by_cases ki:k=i
 · subst k
   by_cases lj:l=j
   · subst l;rw [plus_square ij,Matrix.trace_neg,trace_identity];simp [δ,ij,(Ne.symm ij)]
   · rw [trace_four_zero_of_outside ij (Or.inr rfl) ij lj]
     simp [δ,ij,kl,lj,(Ne.symm lj),(Ne.symm ij),(Ne.symm kl)]
 by_cases li:l=i
 · subst l
   by_cases kj:k=j
   · subst k;rw [plus_reverse (Ne.symm ij),neg_mul,plus_square (Ne.symm ij),neg_neg,trace_identity]
     simp [δ,ij,(Ne.symm ij)]
   · rw [trace_four_zero_of_outside ij (Or.inr rfl) kj ij]
     simp [δ,ij,kj,(Ne.symm kj),ki,(Ne.symm ki),kl,(Ne.symm kl),(Ne.symm ij)]
 rw [trace_four_zero_of_outside ij (Or.inl rfl) ki li]
 simp [δ,ij,kl,(Ne.symm ki),(Ne.symm li)]
#print axioms plus_pair_trace
#print axioms true_chiral_four
end AdS5CFT4.Moduli.RegulatedW
