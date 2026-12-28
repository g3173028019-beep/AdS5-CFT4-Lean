import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic
/-! # Finite-rank charge-one auxiliary radial measure, integrated exactly
n counts the extra colors, so N=n+2. Bare angular Jacobian r⁵ multiplies
the true fermion factor r^(4n); do not treat r as a new spacetime radius. -/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.Localization.InstantonChiRadial
def N (n:ℕ):ℝ:=n+2
def w (n:ℕ) (ρ r:ℝ):=r^(4*n+5)*exp (-(2*ρ^2)*r^2)
def moment (n j:ℕ) (ρ:ℝ):=∫r in Ioi (0:ℝ),r^(2*j)*w n ρ r
theorem exact_moment {ρ:ℝ} (h:0<ρ) (n j:ℕ) :
    moment n j ρ=(2*n+2+j).factorial/(2*(2*ρ^2)^(2*n+3+j)) := by
  let m:=2*n+2+j
  have b:0<2*ρ^2:=by positivity
  have T:=integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=((2*m+1:ℕ):ℝ)) (b:=2*ρ^2)
    (by norm_num) (by linarith only [Nat.cast_nonneg (2*m+1) (α:=ℝ)]) b
  have A : (((2*m+1:ℕ):ℝ)+1)/2=(m:ℝ)+1 := by push_cast;ring
  have B : -(((2*m+1:ℕ):ℝ)+1)/2= -((m+1:ℕ):ℝ) := by push_cast;ring
  rw [A,B,Real.Gamma_nat_eq_factorial,Real.rpow_neg b.le,Real.rpow_natCast] at T
  simp only [Real.rpow_natCast,Real.rpow_two] at T
  have f (r:ℝ):r^(2*j)*w n ρ r=r^(2*m+1)*exp (-(2*ρ^2)*r^2) := by unfold w;rw [←mul_assoc,←pow_add];congr 2;dsimp [m];omega
  unfold moment;simp_rw [f];rw [T,show 2*n+3+j=m+1 by dsimp [m];omega];ring
theorem pos {ρ:ℝ} (h:0<ρ) (n j:ℕ):0<moment n j ρ:=by rw [exact_moment h];positivity
theorem l1 {ρ:ℝ} (h:0<ρ) (n j:ℕ):IntegrableOn (fun r↦r^(2*j)*w n ρ r) (Ioi 0) :=
  Integrable.of_integral_ne_zero (pos h n j).ne'
def expect (n:ℕ) (ρ:ℝ) (F:ℝ→ℝ) := (∫r in Ioi (0:ℝ), F r*w n ρ r)/moment n 0 ρ
def Y (n:ℕ) (ρ r:ℝ):=ρ^2*r^2/N n
/-- The exact variance about the *limiting* squared radius one includes
the bias of the finite gamma law; it is 1/(2N), not just O(1/N). -/
theorem radius_mse {ρ:ℝ} (h:0<ρ) (n:ℕ) :
    expect n ρ (fun r↦(Y n ρ r-1)^2)=1/(2*N n) := by
  have A : IntegrableOn (fun r:ℝ↦(ρ^4/(N n)^2)*(r^(2*2)*w n ρ r)) (Ioi 0):=(l1 h n 2).const_mul _
  have B : IntegrableOn (fun r:ℝ↦(2*ρ^2/N n)*(r^(2*1)*w n ρ r)) (Ioi 0):=(l1 h n 1).const_mul _
  have eqn (r:ℝ) : (Y n ρ r-1)^2*w n ρ r=((ρ^4/(N n)^2)*(r^(2*2)*w n ρ r)-
      (2*ρ^2/N n)*(r^(2*1)*w n ρ r))+r^(2*0)*w n ρ r := by unfold Y;ring
  have AB : IntegrableOn (fun r:ℝ ↦(ρ^4/(N n)^2)*(r^(2*2)*w n ρ r)-(2*ρ^2/N n)*(r^(2*1)*w n ρ r)) (Ioi 0):= A.sub B
  unfold expect;rw [funext eqn,integral_add AB (l1 h n 0),integral_sub A B,integral_const_mul,integral_const_mul]
  change (ρ^4/(N n)^2*moment n 2 ρ-2*ρ^2/N n*moment n 1 ρ+moment n 0 ρ)/moment n 0 ρ=_
  simp only [exact_moment h,N,Nat.add_zero]
  rw [show 2*n+2+2=(2*n+2+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  rw [pow_add,pow_add];norm_num
  field_simp (disch:=positivity) <;>ring
theorem density_size {ρ:ℝ} (h:0<ρ) (n:ℕ) :
    ρ^(4*n+1)*moment n 0 ρ = (2*n+2).factorial/(2^(2*n+4)*ρ^5) := by
  rw [exact_moment h];simp only [Nat.add_zero,mul_pow,←pow_mul]
  rw [show 2*(2*n+3)=4*n+1+5 by omega,pow_add ρ,show 2*n+4=2*n+3+1 by omega,pow_succ (2:ℝ)];field_simp [h.ne'] <;>ring
#print axioms exact_moment
#print axioms radius_mse
#print axioms density_size
end AdS5CFT4.Localization.InstantonChiRadial

