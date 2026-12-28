import AdS5CFT4.SUSY.SchurSupercurrents
/-! Independent Sugawara normalization from the level-k affine SU(2)
vacuum mode contractions, in the E,F,H basis checked previously.
The grade-two vacuum norm and action of J₁ are computed by commuting
actual modes, not by assuming the formula for cSug. Agreement of the
central charges at color N=2 is not itself BRST exactness of T−TSug. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset Matrix
abbrev I:=Fin 3
def B:Matrix I I ℝ:=!![0,1,0;1,0,0;0,0,1/2]
def Bi:Matrix I I ℝ:=!![0,1,0;1,0,0;0,0,2]
def fstr(a b c:I):ℝ:=
 if a=0 ∧ b=1 ∧ c=2 then 2 else
 if a=1 ∧ b=0 ∧ c=2 then -2 else
 if a=2 ∧ b=0 ∧ c=0 then 1 else
 if a=0 ∧ b=2 ∧ c=0 then -1 else
 if a=2 ∧ b=1 ∧ c=1 then -1 else
 if a=1 ∧ b=2 ∧ c=1 then 1 else 0
theorem inverse_form:B*Bi=1:=by
 ext a b;fin_cases a <;>fin_cases b <;>norm_num [B,Bi,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]
/-- Grade one J^a_1 acting on J^b_{-1}J^c_{-1} vacuum.
The third term comes from the zero mode acting on the second letter. -/
def step(k:ℝ)(a b c d:I):ℝ:=
 k*(B a b*(if c=d then 1 else 0)+B a c*(if b=d then 1 else 0))+
 ∑e:I,fstr a b e*fstr e c d
def contractedStep(k:ℝ)(a d:I):ℝ:=∑b:I,∑c:I,Bi b c*step k a b c d
theorem actual_mode_action(k:ℝ)(a d:I):
 contractedStep k a d=2*(k+2)*(if a=d then 1 else 0):=by
  fin_cases a <;>fin_cases d <;>norm_num [contractedStep,step,B,Bi,fstr,Fin.sum_univ_three] <;>ring
/-- Actual four-mode vacuum scalar. The bra ordering of the symmetric
invariant quadratic state is immaterial. -/
def gram(k:ℝ)(a b c d:I):ℝ:=
 ∑e:I,step k b c d e*k*B a e
def sugNorm(k:ℝ):ℝ:=∑a:I,∑b:I,∑c:I,∑d:I,Bi a b*Bi c d*gram k a b c d
theorem actual_quadratic_norm(k:ℝ):sugNorm k=6*k*(k+2):=by
  unfold sugNorm gram
  norm_num [Bi,B,step,fstr,Fin.sum_univ_three] <;>ring
def sugCentral(k:ℝ):ℝ:=2*sugNorm k/(2*(k+2))^2
theorem physical_sug(k:ℝ)(K:k+2≠0):
 sugCentral k=3*k/(k+2):=by
  unfold sugCentral;rw [actual_quadratic_norm];field_simp [K];ring
theorem normalized_action(k:ℝ)(K:k+2≠0)(a d:I):
 contractedStep k a d/(2*(k+2))=(if a=d then 1 else 0):=by
  rw [actual_mode_action];field_simp [K]
def levelN(N:ℕ):ℝ:= -((N:ℝ)^2-1)/2
theorem noncritical {N:ℕ}(H:2≤N):levelN N+2≠0:=by
  by_cases n:N=2
  · subst N;norm_num [levelN]
  · have Q:3≤N:=by omega
    have Qr:(3:ℝ)≤N:=by exact_mod_cast Q
    unfold levelN;intro Z;nlinarith
theorem unique_match {N:ℕ}(H:2≤N):
 sugCentral (levelN N)= -3*((N:ℝ)^2-1) ↔ N=2:=by
  have K:=noncritical H
  have R:(2:ℝ)≤N:=by exact_mod_cast H
  rw [physical_sug _ K]
  constructor
  · intro E
    have T:3*levelN N=(-3*((N:ℝ)^2-1))*(levelN N+2):=(div_eq_iff K).mp E
    unfold levelN at T
    have Q:(N:ℝ)^2-1≠0:=by intro Z;nlinarith
    have F:((N:ℝ)^2-1)*((N:ℝ)^2-4)=0:=by linear_combination -2/3*T
    have V:(N:ℝ)^2=4:=by linarith [(mul_eq_zero.mp F).resolve_left Q]
    by_contra h
    have U:3≤N:=by omega
    have W:(3:ℝ)≤N:=by exact_mod_cast U
    nlinarith
  · intro n;subst N;norm_num [levelN]
#print axioms actual_mode_action
#print axioms actual_quadratic_norm
#print axioms unique_match
end AdS5CFT4.SUSY.Schur
