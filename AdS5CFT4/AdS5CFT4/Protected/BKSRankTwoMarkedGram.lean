import AdS5CFT4.Protected.BKSRankTwoSourceGram
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open MvPolynomial Finset
open scoped Classical ComplexConjugate BigOperators
local notation "A₀" => (X (0:Fin 3):InvPoly)
local notation "C₀" => (X (2:Fin 3):InvPoly)
lemma rank2_marked_succX(t a b:ℕ):rank2Marked t (a+1) b=A₀*rank2Marked t a b:=by simp [rank2Marked,pow_succ',mul_assoc]
lemma rank2_marked_succY(t a b:ℕ):rank2Marked t a (b+1)=C₀*rank2Marked t a b:=by simp [rank2Marked,pow_succ',mul_assoc,mul_comm,mul_left_comm]
def rank2SourceNorm(p q:ℕ):ℂ:=rank2InvGram (rank2Source p q) (rank2Source p q)
lemma rank2_norm_succX(p q:ℕ):rank2SourceNorm (p+1) q=(rank2RadCoeff p:ℂ)*rank2SourceNorm p q:=by unfold rank2SourceNorm;rw [actual_rank2_Gram_source_norm,actual_rank2_Gram_source_norm,rank2_odd_fact_succ,Nat.cast_mul];ring
lemma rank2_norm_succY(p q:ℕ):rank2SourceNorm p (q+1)=(rank2RadCoeff q:ℂ)*rank2SourceNorm p q:=by unfold rank2SourceNorm;rw [actual_rank2_Gram_source_norm,actual_rank2_Gram_source_norm,rank2_odd_fact_succ,Nat.cast_mul];ring
lemma rank2_row_raiseX(t a b:ℕ)(h:(2*(t:ℂ)+1)*rank2InvGram (rank2Marked t a b) (rank2Source (t+a) (t+b))=rank2SourceNorm (t+a) (t+b)):
 (2*(t:ℂ)+1)*rank2InvGram (rank2Marked t (a+1) b) (rank2Source (t+(a+1)) (t+b))=rank2SourceNorm (t+(a+1)) (t+b):=by
 rw [show t+(a+1)=t+a+1 by omega,rank2_marked_succX,rank2_Gram_raiseX,rank2_norm_succX]
 linear_combination (rank2RadCoeff (t+a):ℂ)*h
lemma rank2_row_raiseY(t a b:ℕ)(h:(2*(t:ℂ)+1)*rank2InvGram (rank2Marked t a b) (rank2Source (t+a) (t+b))=rank2SourceNorm (t+a) (t+b)):
 (2*(t:ℂ)+1)*rank2InvGram (rank2Marked t a (b+1)) (rank2Source (t+a) (t+(b+1)))=rank2SourceNorm (t+a) (t+(b+1)):=by
 rw [show t+(b+1)=t+b+1 by omega,rank2_marked_succY,rank2_Gram_raiseY,rank2_norm_succY]
 linear_combination (rank2RadCoeff (t+b):ℂ)*h
theorem actual_rank2_marked_row(t a b:ℕ):(2*(t:ℂ)+1)*rank2InvGram (rank2Marked t a b) (rank2Source (t+a) (t+b))=rank2SourceNorm (t+a) (t+b):=by
 induction a with
 |zero=>
   induction b with
   |zero=>simpa [rank2Marked,rank2SourceNorm] using actual_rank2_Gram_row_base t
   |succ b ih=>exact rank2_row_raiseY t 0 b ih
 |succ a ih=>exact rank2_row_raiseX t a b ih
lemma rank2SourceNorm_ne_zero(p q:ℕ):rank2SourceNorm p q≠0:=by
 rw [rank2SourceNorm,actual_rank2_Gram_source_norm]
 exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (2*p+1)) (by exact_mod_cast Nat.factorial_ne_zero (2*q+1))
theorem actual_rank2_source_marked_ratio(p q t:ℕ)(h:t≤min p q):rank2InvGram (rank2Source p q) (rank2Marked t (p-t) (q-t))=rank2SourceNorm p q/(2*(t:ℂ)+1):=by
 have hp:t≤p:=h.trans (min_le_left _ _)
 have hq:t≤q:=h.trans (min_le_right _ _)
 have E:=actual_rank2_marked_row t (p-t) (q-t)
 rw [show t+(p-t)=p by omega,show t+(q-t)=q by omega] at E
 have J:=congrArg conj E
 simp only [rank2SourceNorm,map_mul,map_add,map_natCast,map_ofNat,map_one,rank2_Gram_conj] at J
 have Z:2*(t:ℂ)+1≠0:=by exact_mod_cast (show 2*t+1≠0 by omega)
 apply (eq_div_iff Z).2
 unfold rank2SourceNorm
 rw [mul_comm];exact J
#print axioms actual_rank2_marked_row
#print axioms rank2SourceNorm_ne_zero
#print axioms actual_rank2_source_marked_ratio
end AdS5CFT4.Protected.TwoLoopBPS
