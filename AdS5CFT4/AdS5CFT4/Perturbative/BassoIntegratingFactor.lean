import AdS5CFT4.Perturbative.BassoBetheResolvent
/-! # Primitive of the actual linearized Bethe equation
Gaussian/Bessel period conditions are not imposed. Away from 0,±1 we
construct a *single-valued* primitive from the resolvent and derive its jet
from the differential equation and its two separately derived endpoint rows. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Basso
open Complex
set_option linter.unusedSimpArgs false
def E (L x:ℂ):=Complex.exp (-(L/2)*(x+x⁻¹))
def factor (k:ℕ) (L x:ℂ):=x^(k+3)*E L x/(x^2-1)
def part (j S L Γ x:ℂ):= -(L*S)/(2*j)-Γ/(2*x)
def primitive (k:ℕ) (S L Γ:ℂ) (G:ℂ→ℂ) (x:ℂ):=factor k L x*(G x-part (k+1) S L Γ x)
theorem E_derivative (L:ℂ) {x:ℂ} (X:x≠0):HasDerivAt (E L) (E L x*(-(L/2)*(1-(x^2)⁻¹))) x:=by
  apply ((Complex.hasDerivAt_exp _).comp x (((hasDerivAt_id x).fun_add (hasDerivAt_inv X)).const_mul (-(L/2)))).congr_deriv
  simp only [E,id_eq];rfl

theorem factor_derivative (k:ℕ) (L:ℂ) {x:ℂ} (X:x≠0) (D:x^2-1≠0):
    HasDerivAt (factor k L) (factor k L x*drift (k+1) L x/kinetic x) x:=by
  have A:=(hasDerivAt_pow (k+3) x).fun_mul (E_derivative L X)
  apply (A.fun_div ((hasDerivAt_pow 2 x).sub_const 1) D).congr_deriv
  rw [show k+3-1=k+2 by omega]
  simp only [factor,drift,kinetic,Nat.add_sub_cancel,pow_add,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
    reduceCtorEq, Nat.reduceSub,pow_one,sub_zero]
  field_simp [X,D];ring

theorem part_derivative (j S L Γ:ℂ) {x:ℂ} (X:x≠0):
    HasDerivAt (part j S L Γ) (Γ/(2*x^2)) x:=by
  have H:HasDerivAt (fun y:ℂ=> -(L*S)/(2*j)-(Γ/2)*y⁻¹) (Γ/(2*x^2)) x:=by
    apply ((hasDerivAt_inv X).const_mul (Γ/2) |>.const_sub (-(L*S)/(2*j))).congr_deriv
    field_simp [X] <;> ring
  convert H using 1
  funext y;unfold part;ring

theorem source_after_shift {j S L Γ c p m x:ℂ} (J:j≠0) (X:x≠0)
    (C:L*c= -(j+1)*Γ) (P:2*j*p= -j*Γ-L*S) (M:2*j*m=j*Γ-L*S):
    forcing S L c p m x-kinetic x*(Γ/(2*x^2))-drift j L x*part j S L Γ x=
    -(L/(4*j))*(Γ*j/x+L*S)*(x^2-1)^2:=by
  have A:p=(-j*Γ-L*S)/(2*j):=(eq_div_iff (mul_ne_zero (by norm_num) J)).mpr (by linear_combination P)
  have B:m=(j*Γ-L*S)/(2*j):=(eq_div_iff (mul_ne_zero (by norm_num) J)).mpr (by linear_combination M)
  unfold forcing kinetic drift part;rw [A,B,C];field_simp [J,X];ring

theorem primitive_jet {k:ℕ} {S L:ℂ} (G:ℂ→ℂ) 
    (P:regularAt (k+1) S L (G 0) (G 1) (G (-1)) G 1)
    (M:regularAt (k+1) S L (G 0) (G 1) (G (-1)) G (-1))
    {x:ℂ} (X:x≠0) (D:x^2-1≠0) (V:DifferentiableAt ℂ G x)
    (K:kinetic x*deriv G x+drift (k+1) L x*G x=forcing S L (G 0) (G 1) (G (-1)) x):
    let j:ℂ:=k+1
    let Γ:=G (-1)-G 1
    HasDerivAt (primitive k S L Γ G) (-(L/(4*j))*(Γ*j*x^k+L*S*x^(k+1))*E L x) x:=by
  let j:ℂ:=k+1;let Γ:=G (-1)-G 1
  have J:j≠0:=by dsimp [j];exact_mod_cast Nat.succ_ne_zero k
  have H:=eliminate_endpoints G P M
  have W:=source_after_shift (j:=j) J X H.1 H.2.1 H.2.2
  have N:kinetic x≠0:=mul_ne_zero (pow_ne_zero _ X) D
  have Y:deriv G x=(forcing S L (G 0) (G 1) (G (-1)) x-drift j L x*G x)/kinetic x:=
    (eq_div_iff N).mpr (by linear_combination K)
  have A:=(factor_derivative k L X D).fun_mul (V.hasDerivAt.fun_sub (part_derivative j S L Γ X))
  apply A.congr_deriv
  change factor k L x*drift j L x/kinetic x*(G x-part j S L Γ x)+factor k L x*(deriv G x-Γ/(2*x^2))=_
  rw [Y,show factor k L x*drift j L x/kinetic x*(G x-part j S L Γ x)+
    factor k L x*((forcing S L (G 0) (G 1) (G (-1)) x-drift j L x*G x)/kinetic x-Γ/(2*x^2))=
    factor k L x/kinetic x*(forcing S L (G 0) (G 1) (G (-1)) x-kinetic x*(Γ/(2*x^2))-drift j L x*part j S L Γ x) by field_simp [N,X];ring]
  rw [W];change factor k L x/kinetic x*_= -(L/(4*j))*(Γ*j*x^k+L*S*x^(k+1))*E L x
  unfold factor kinetic;rw [pow_add,pow_succ];field_simp [X,D,J];ring
end AdS5CFT4.Perturbative.Basso
#print axioms AdS5CFT4.Perturbative.Basso.primitive_jet
