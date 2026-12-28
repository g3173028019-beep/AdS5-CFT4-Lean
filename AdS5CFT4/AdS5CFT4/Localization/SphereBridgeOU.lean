import AdS5CFT4.Localization.Hermite
/-! # Genuine Gaussian conditional Hermite propagation
For Y=ρx+cZ, Z standard real normal, ρ²+c²=1, every ordinary
probabilists' Hermite obeys E[He_n(Y)|x]=ρ^nHe_n(x).
The proof uses the actual Gaussian Stein integral on the
composed polynomial and a true induction, not a formal generating
series or an unverified Mehler kernel.
-/
noncomputable section
open MeasureTheory Polynomial Real
namespace AdS5CFT4.Localization.SphereBridge
def h(n:ℕ)(x:ℝ):ℝ:=(hermiteR n).eval x
def uPoly(a c:ℝ):ℝ[X]:=C a+C c*X
def hPoly(n:ℕ)(a c:ℝ):ℝ[X]:=(hermiteR n).comp (uPoly a c)
def conditional(n:ℕ)(a c:ℝ):ℝ:=gaussianPoly (hPoly n a c) 0
theorem hPoly_read(n:ℕ)(a c y:ℝ):(hPoly n a c).eval y=h n (a+c*y):=by simp [hPoly,uPoly,h]
theorem actual_conditional(n:ℕ)(a c:ℝ):conditional n a c=∫y:ℝ,h n (a+c*y) ∂stdGaussian:=by
  unfold conditional gaussianPoly
  simp_rw [hPoly_read,zero_mul,exp_zero,mul_one]
theorem conditional_i(n:ℕ)(a c:ℝ):Integrable (fun y:ℝ↦h n (a+c*y)) stdGaussian:=by
  simpa only [hPoly_read,zero_mul,exp_zero,mul_one] using integrable_gaussianPoly (hPoly n a c) 0
theorem h_one(x:ℝ):h 1 x=x:=by unfold h;rw [show 1=0+1 by rfl,hermiteR_raise];simp
theorem conditional_zero(a c:ℝ):conditional 0 a c=1:=by
  simp [conditional,hPoly,gaussianPoly]
theorem conditional_one(a c:ℝ):conditional 1 a c=a:=by
  rw [actual_conditional]
  simp_rw [h_one]
  have I:Integrable (fun y:ℝ↦y) stdGaussian:=by simpa using integrable_tiltedMoment 1 0
  rw [integral_add (integrable_const a) (I.const_mul c),integral_const_mul]
  have E:(∫y:ℝ,y ∂stdGaussian)=tiltedMoment 1 0:=by simp [tiltedMoment]
  rw [E,tiltedMoment_one];simp
theorem composed_derivative(n:ℕ)(a c:ℝ):
    (hPoly (n+1) a c).derivative=C (c*((n+1:ℕ):ℝ))*hPoly n a c:=by
  unfold hPoly uPoly
  rw [derivative_comp,hermiteR_lower]
  simp [←C_mul,mul_assoc]
theorem composed_raise(n:ℕ)(a c:ℝ):
    hPoly (n+2) a c=C a*hPoly (n+1) a c+
      C c*(X*hPoly (n+1) a c)-C ((n+1:ℕ):ℝ)*hPoly n a c:=by
  unfold hPoly
  rw [show n+2=(n+1)+1 by omega,hermiteR_raise,hermiteR_lower]
  simp [uPoly];ring
theorem conditional_recur(n:ℕ)(a c:ℝ):
    conditional (n+2) a c=a*conditional (n+1) a c+((n+1:ℕ):ℝ)*(c^2-1)*conditional n a c:=by
  unfold conditional
  rw [composed_raise,gaussianPoly_sub,gaussianPoly_add,gaussianPoly_C_mul,gaussianPoly_C_mul,gaussianPoly_C_mul,
    gaussianPoly_stein,composed_derivative,gaussianPoly_C_mul]
  ring
theorem h_recur(n:ℕ)(x:ℝ):h (n+2) x=x*h (n+1) x-((n+1:ℕ):ℝ)*h n x:=by
  unfold h
  rw [show n+2=(n+1)+1 by omega,hermiteR_raise,hermiteR_lower];simp
theorem conditional_mehler(n:ℕ)(rho c x:ℝ)(S:rho^2+c^2=1):
    conditional n (rho*x) c=rho^n*h n x:=by
  induction n using Nat.twoStepInduction with
  | zero=>simp [conditional_zero,h]
  | one=>simp [conditional_one,h_one]
  | more n A B=>
    rw [conditional_recur,A,B,h_recur]
    have D:c^2-1= -rho^2:=by linarith
    rw [D,show n+2=(n+1)+1 by omega,pow_succ,pow_succ]
    ring
theorem actual_mehler(n:ℕ)(rho c x:ℝ)(S:rho^2+c^2=1):
    (∫y:ℝ,h n (rho*x+c*y) ∂stdGaussian)=rho^n*h n x:=
  (actual_conditional n (rho*x) c).symm.trans (conditional_mehler n rho c x S)
#print axioms conditional_recur
#print axioms actual_mehler
end AdS5CFT4.Localization.SphereBridge
