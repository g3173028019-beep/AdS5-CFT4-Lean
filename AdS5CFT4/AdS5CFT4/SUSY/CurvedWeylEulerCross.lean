import AdS5CFT4.SUSY.CurvedWeylCurvature
/-! Signed Lorentz contractions of an arbitrary curved Riemann
with the actual Weyl Schouten increment. The mixed curvature
term, absent on flat space, is essential for the Einstein-tensor
term in the dilaton Wess-Zumino action. -/
noncomputable section
open Matrix BigOperators Finset
namespace AdS5CFT4.SUSY.CurvedWeyl
open AdS5CFT4.Moduli.CoulombDilaton
local notation "M" => Matrix Ix Ix ℝ
def inn2(A B:M):ℝ:=∑i:Ix,∑j:Ix,sign i*sign j*A i j*B i j
def inn4(R S:R4):ℝ:=∑k:Ix,∑i:Ix,∑a:Ix,∑b:Ix,
 sign k*sign i*sign a*sign b*R k i a b*S k i a b
def oneTerm(R:R4)(P:M)(k i a b:Ix):ℝ:=
 sign k*sign i*sign a*sign b*R k i a b*flat k a*P i b
lemma term_decomp(R:R4)(P:M)
 (h1:∀k i a b,R k i a b= -R i k a b)(h2:∀k i a b,R k i a b= -R k i b a)(k i a b:Ix):
 sign k*sign i*sign a*sign b*R k i a b*WedgeS P k i a b=
 oneTerm R P k i a b+oneTerm R P k i b a+oneTerm R P i k a b+oneTerm R P i k b a:=by
 unfold oneTerm WedgeS
 rw [h2 k i b a,h1 i k a b,h2 i k b a,h1 i k a b]
 ring
lemma oneTerm_diag(R:R4)(P:M)(k i:Ix):
 (∑a:Ix,∑b:Ix,oneTerm R P k i a b)=
 ∑b:Ix,sign k*sign i*sign b*R k i k b*P i b:=by
 rw [sum_eq_single k]
 · apply sum_congr rfl
   intro b _
   unfold oneTerm
   simp only [flat,δ,↓reduceIte,one_mul]
   linear_combination (sign k*sign i*sign b*R k i k b*P i b)*sign_sq k
 · intro a _ h
   simp [oneTerm,flat,δ,Ne.symm h]
 · simp
lemma oneTerm_total(R:R4)(P:M):
 (∑k:Ix,∑i:Ix,∑a:Ix,∑b:Ix,oneTerm R P k i a b)=inn2 (ric4 R) P:=by
 simp_rw [oneTerm_diag]
 rw [sum_comm]
 unfold inn2 ric4
 apply sum_congr rfl
 intro i _
 rw [sum_comm]
 apply sum_congr rfl
 intro b _
 rw [mul_sum,sum_mul]
 apply sum_congr rfl
 intro k _
 ring
theorem actual_cross_wedge(R:R4)(P:M)
 (h1:∀k i a b,R k i a b= -R i k a b)(h2:∀k i a b,R k i a b= -R k i b a):
 inn4 R (WedgeS P)=4*inn2 (ric4 R) P:=by
 unfold inn4
 simp_rw [term_decomp R P h1 h2,Finset.sum_add_distrib]
 have A:(∑k:Ix,∑i:Ix,∑a:Ix,∑b:Ix,oneTerm R P k i b a)=
  ∑k:Ix,∑i:Ix,∑a:Ix,∑b:Ix,oneTerm R P k i a b:=by
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro i _
  exact sum_comm
 have B:(∑k:Ix,∑i:Ix,∑a:Ix,∑b:Ix,oneTerm R P i k a b)=
  ∑k:Ix,∑i:Ix,∑a:Ix,∑b:Ix,oneTerm R P k i a b:=sum_comm
 have C:(∑k:Ix,∑i:Ix,∑a:Ix,∑b:Ix,oneTerm R P i k b a)=
  ∑k:Ix,∑i:Ix,∑a:Ix,∑b:Ix,oneTerm R P k i a b:=by rw [sum_comm,A]
 rw [A,B,C,oneTerm_total]
 ring
theorem actual_ric_wedge(P:M)(i j:Ix):ric4 (WedgeS P) i j=RicS P i j:=by
 unfold ric4 WedgeS RicS box
 fin_cases i <;> fin_cases j <;>
  norm_num [flat,δ,sign,Fin.sum_univ_succ] <;>ring
lemma actual_ric_add(R S:R4):ric4 (fun k i a b=>R k i a b+S k i a b)=ric4 R+ric4 S:=by
 apply Matrix.ext
 intro i j
 simp [ric4,mul_add,Finset.sum_add_distrib]
#print axioms actual_cross_wedge
#print axioms actual_ric_wedge
#print axioms actual_ric_add
end AdS5CFT4.SUSY.CurvedWeyl
