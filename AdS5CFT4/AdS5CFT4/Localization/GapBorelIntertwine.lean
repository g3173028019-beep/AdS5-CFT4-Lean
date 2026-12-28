import AdS5CFT4.Localization.GapBorelLinear
import AdS5CFT4.Localization.GapPolynomialRank
/-! # Polynomial-to-Borel radial Casimir intertwiner
The Gaussian integration-by-parts operator and the Borel Euler
operator agree on every monomial of the true polynomial space.
This is a linear proof, not a fit to the first two ranks.
-/
noncomputable section
open Real Polynomial Finset
namespace AdS5CFT4.Localization.GapRank
open GapBorel

def xp(p:ℝ[X]):ℝ[X]:=X*p.derivative

theorem op_expanded(p:ℝ[X]):
    op p=C (1/4:ℝ)*(xp (xp p)-p-X^2*(xp p+p)+C (1/4:ℝ)*X^4*p):=by
  unfold op shift xp
  simp only [derivative_sub,derivative_add,derivative_mul,derivative_C,derivative_X,derivative_pow,
    zero_mul,zero_add,one_mul,mul_one,Nat.cast_ofNat,show (2:ℕ)-1=1 by norm_num,pow_one]
  apply Polynomial.funext
  intro x
  simp only [eval_mul,eval_C,eval_add,eval_sub,eval_pow,eval_X]
  ring

theorem op_add(p q:ℝ[X]):op (p+q)=op p+op q:=by
  simp only [op_expanded,xp,derivative_add,mul_add]
  ring

theorem xp_mono(k:ℕ)(c:ℝ):xp (monomial k c)=monomial k ((k:ℝ)*c):=by
  unfold xp
  cases k with
  | zero=>simp
  | succ k=>rw [derivative_monomial_succ,X_mul_monomial]
            congr 1 <;> push_cast <;>ring

theorem op_mono(k:ℕ)(c:ℝ):
    op (monomial k c)=monomial k ((((k:ℝ)^2-1)/4)*c)+
      monomial (k+2) (-((k:ℝ)+1)/4*c)+monomial (k+4) (c/16):=by
  rw [op_expanded,xp_mono,xp_mono]
  apply Polynomial.funext
  intro x
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_monomial,eval_X,pow_add]
  ring

def weightL(k:ℕ)(t:ℝ):ℝ:=if k%2=0 then 3/2*4^(k/2)*Lh (k/2) t else 0
def liftL(p:ℝ[X])(t:ℝ):ℝ:=p.sum (fun k c↦c*weightL k t)
theorem liftL_add(p q:ℝ[X])(t:ℝ):liftL (p+q) t=liftL p t+liftL q t:=by
  unfold liftL
  apply Polynomial.sum_add_index <;> intros <;>ring
theorem liftL_mono(k:ℕ)(c t:ℝ):liftL (monomial k c) t=c*weightL k t:=by
  unfold liftL
  exact sum_monomial_index (n:=k) c (fun j a↦a*weightL j t) (zero_mul _)

theorem lift_intertwine(p:ℝ[X])(t:ℝ):liftWeight (op p) t=liftL p t:=by
  induction p using Polynomial.induction_on' with
  | add p q P Q=>rw [op_add,lift_add,liftL_add,P,Q]
  | monomial k c=>
    rw [op_mono,lift_add,lift_add,lift_mono,lift_mono,lift_mono,liftL_mono]
    rcases (show ∃h:ℕ,k=2*h∨k=2*h+1 from ⟨k/2,by omega⟩) with ⟨h,rfl|rfl⟩
    · rw [show 2*h+2=2*(h+1) by omega,show 2*h+4=2*(h+2) by omega,
        weight_even,weight_even,weight_even]
      unfold weightL
      simp only [Nat.mul_mod_right,if_true,Nat.mul_div_cancel_left _ (by decide:0<2)]
      unfold Lh
      push_cast
      rw [show (4:ℝ)^(h+2)=4^h*16 by rw [pow_add];norm_num]
      rw [pow_succ]
      ring
    · have A:2*h+1+2=2*(h+1)+1:=by omega
      have B:2*h+1+4=2*(h+2)+1:=by omega
      rw [A,B,weight_odd,weight_odd,weight_odd]
      unfold weightL
      rw [if_neg (by omega)]
      ring
#print axioms op_mono
#print axioms lift_intertwine
end AdS5CFT4.Localization.GapRank
