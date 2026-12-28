import AdS5CFT4.Protected.BKSRankTwoRadialPowers
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open MvPolynomial Finset
open scoped Classical ComplexConjugate BigOperators
local notation "A₀" => (X (0:Fin 3):InvPoly)
local notation "B₀" => (X (1:Fin 3):InvPoly)
local notation "C₀" => (X (2:Fin 3):InvPoly)
lemma rank2_src_succX(p q:ℕ):rank2Source (p+1) q=A₀*rank2Source p q:=by simp [rank2Source,pow_succ',mul_assoc]
lemma rank2_src_succY(p q:ℕ):rank2Source p (q+1)=C₀*rank2Source p q:=by simp [rank2Source,pow_succ',mul_comm,mul_assoc,mul_left_comm]
lemma rank2_Gram_raiseX(F:InvPoly)(p q:ℕ):rank2InvGram (A₀*F) (rank2Source (p+1) q)=(rank2RadCoeff p:ℂ)*rank2InvGram F (rank2Source p q):=by rw [actual_rank2_radLapX_adjoint,actual_rank2_radX_source,rank2_Gram_scaleR]
lemma rank2_Gram_raiseY(F:InvPoly)(p q:ℕ):rank2InvGram (C₀*F) (rank2Source p (q+1))=(rank2RadCoeff q:ℂ)*rank2InvGram F (rank2Source p q):=by rw [actual_rank2_radLapY_adjoint,actual_rank2_radY_source,rank2_Gram_scaleR]
theorem actual_rank2_Gram_X_base(n b q:ℕ):rank2InvGram (rank2Source n q) (rank2Source n b)=(Nat.factorial (2*n+1):ℂ)*rank2InvGram (C₀^q) (C₀^b):=by
 induction n with
 |zero=>simp [rank2Source]
 |succ n ih=>
   rw [rank2_src_succX n q,rank2_Gram_raiseX,ih,rank2_odd_fact_succ,Nat.cast_mul]
   ring
theorem actual_rank2_Gram_Y_norm(q:ℕ):rank2InvGram (C₀^q) (C₀^q)=(Nat.factorial (2*q+1):ℂ):=by
 induction q with
 |zero=>simpa using rank2_Gram_one
 |succ q ih=>
   have H:=rank2_Gram_raiseY (C₀^q) 0 q
   have T:rank2InvGram (C₀^(q+1)) (C₀^(q+1))=(rank2RadCoeff q:ℂ)*rank2InvGram (C₀^q) (C₀^q):=by simpa [rank2Source,pow_succ'] using H
   rw [T,ih,rank2_odd_fact_succ,Nat.cast_mul]
theorem actual_rank2_Gram_source_norm(p q:ℕ):rank2InvGram (rank2Source p q) (rank2Source p q)=(Nat.factorial (2*p+1):ℂ)*(Nat.factorial (2*q+1):ℂ):=by rw [actual_rank2_Gram_X_base,actual_rank2_Gram_Y_norm]
theorem actual_rank2_Gram_B_base(n b q:ℕ):rank2InvGram (rank2Source n q) (B₀^(2*n)*C₀^b)=(Nat.factorial (2*n):ℂ)*rank2InvGram (C₀^q) (C₀^(b+n)):=by
 induction n generalizing b with
 |zero=>simp [rank2Source]
 |succ n ih=>
   rw [rank2_src_succX n q,actual_rank2_radLapX_adjoint,actual_rank2_radX_mixed,rank2_Gram_scaleR,ih (b+1),rank2_even_fact_succ,Nat.cast_mul]
   rw [show b+1+n=b+(n+1) by omega]
   ring
theorem actual_rank2_Gram_row_base(t:ℕ):(2*(t:ℂ)+1)*rank2InvGram (B₀^(2*t)) (rank2Source t t)=rank2InvGram (rank2Source t t) (rank2Source t t):=by
 have E:=actual_rank2_Gram_B_base t 0 t
 simp only [pow_zero,mul_one,zero_add] at E
 have J:=congrArg conj E
 simp only [rank2_Gram_conj,map_mul,map_natCast] at J
 rw [J,actual_rank2_Gram_X_base,Nat.factorial_succ,Nat.cast_mul]
 push_cast
 ring
#print axioms actual_rank2_Gram_source_norm
#print axioms actual_rank2_Gram_B_base
#print axioms actual_rank2_Gram_row_base
end AdS5CFT4.Protected.TwoLoopBPS
