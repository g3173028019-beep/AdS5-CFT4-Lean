import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic
/-! # K3 Vafa-Witten's exact eta components
The mathematical eta-product is Mathlib's actual infinite product,
with its independently checked discriminant S and T transformations.
The K3 Euler-characteristic and topological-twist identification of
this modular function are physical/geometric inputs of hep-th/9408074,
Eqs.4.10--4.13. No instanton-moduli-space existence theorem is assumed
for this mathematical modular calculation.
-/
open Complex UpperHalfPlane ModularForm SlashInvariantForm
open scoped MatrixGroups
noncomputable section
namespace AdS5CFT4.Localization.VafaWittenEta
def G(z:ℍ):ℂ:=(ModularForm.discriminant z)⁻¹
theorem product(z:ℍ):G z=(Function.Periodic.qParam 1 z*∏'j,(1-eta_q j z)^24)⁻¹:=by rw [G,discriminant_eq_q_prod]
theorem nonzero(z:ℍ):G z≠0:=inv_ne_zero (discriminant_ne_zero z)
def S(z:ℍ):ℍ:=ModularGroup.S•z
def T(z:ℍ):ℍ:=ModularGroup.T•z
def minus(z:ℍ):ℍ:=(-1:ℝ)+ᵥ z
theorem S_coe(z:ℍ):(S z:ℂ)= -1/(z:ℂ):=by rw [S,modular_S_smul];simp [neg_div]
theorem T_coe(z:ℍ):(T z:ℂ)=1+(z:ℂ):=by rw [T,modular_T_smul];simp
theorem minus_coe(z:ℍ):(minus z:ℂ)= -1+(z:ℂ):=by simp [minus]
theorem gT(z:ℍ):G (T z)=G z:=by
  have E:=congrFun discriminant_T_invariant z
  rw [SL_slash_apply] at E
  rw [show denom ModularGroup.T z=1 by simp [denom],one_zpow,mul_one] at E
  exact congrArg Inv.inv E
theorem gS(z:ℍ):G (S z)=G z/(z:ℂ)^12:=by
  have E:=congrFun discriminant_S_invariant z
  rw [SL_slash_apply] at E
  simp [denom] at E
  have D:ModularForm.discriminant (S z)=(z:ℂ)^12*ModularForm.discriminant z:=by
    have H:= (div_eq_iff (pow_ne_zero 12 (ne_zero z))).mp
      (show ModularForm.discriminant (S z)/(z:ℂ)^12=ModularForm.discriminant z from by simpa [S,div_eq_mul_inv] using E)
    simpa [mul_comm] using H
  unfold G
  rw [D]
  field_simp [ne_zero z,discriminant_ne_zero z] <;>ring
theorem gm(z:ℍ):G (minus z)=G z:=by
  have E:T (minus z)=z:=by ext;rw [T_coe,minus_coe];ring
  rw [←gT (minus z),E]
def two(z:ℍ):ℍ:=⟨2*(z:ℂ),by simp [mul_im,z.im_pos]⟩
def half(z:ℍ):ℍ:=⟨(z:ℂ)/2,by
  have E:((z:ℂ)/2).im=z.im/2:=by simp [div_im]
  rw [E];exact div_pos z.im_pos (by norm_num)⟩
def shifted(z:ℍ):ℍ:=half (T z)
theorem two_coe(z:ℍ):(two z:ℂ)=2*(z:ℂ):=rfl
theorem half_coe(z:ℍ):(half z:ℂ)=(z:ℂ)/2:=rfl
theorem shifted_coe(z:ℍ):(shifted z:ℂ)=((z:ℂ)+1)/2:=by rw [shifted,half_coe,T_coe];ring
def A(z:ℍ):ℂ:=G (two z)
def B(z:ℍ):ℂ:=G (half z)
def etaShift(z:ℍ):ℂ:=G (shifted z)
def w(z:ℍ):ℂ:=1/(z:ℂ)^12
theorem A_S(z:ℍ):A (S z)=2^12*w z*B z:=by
  have E:two (S z)=S (half z):=by
    ext;rw [two_coe,S_coe,S_coe,half_coe];field_simp [ne_zero z]
  rw [A,E,gS,half_coe];unfold w B
  field_simp [ne_zero z] <;>ring
theorem B_S(z:ℍ):B (S z)=((2:ℂ)^12)⁻¹*w z*A z:=by
  have E:half (S z)=S (two z):=by
    ext;rw [half_coe,S_coe,S_coe,two_coe];field_simp [ne_zero z]
  rw [B,E,gS,two_coe];unfold w A
  field_simp [ne_zero z] <;>ring
theorem C_S(z:ℍ):etaShift (S z)=w z*etaShift z:=by
  let v:=shifted z
  let a:=minus v
  let b:=minus (minus (S a))
  have V:(v:ℂ)=((z:ℂ)+1)/2:=shifted_coe z
  have A':(a:ℂ)=((z:ℂ)-1)/2:=by dsimp [a];rw [minus_coe,V];ring
  have B':(b:ℂ)= -2-1/(a:ℂ):=by dsimp [b];rw [minus_coe,minus_coe,S_coe];ring
  have AB:(a:ℂ)*(b:ℂ)= -(z:ℂ):=by rw [B'];field_simp [ne_zero a];linear_combination -2*A'
  have H:shifted (S z)=S b:=by
    ext;rw [shifted_coe,S_coe,S_coe]
    have K:(b:ℂ)= -(z:ℂ)/(a:ℂ):=(eq_div_iff (ne_zero a)).2 (by rw [mul_comm];exact AB)
    rw [K,A'];field_simp [ne_zero z,show (z:ℂ)-1≠0 by rw [←show 2*(a:ℂ)=(z:ℂ)-1 by rw [A'];ring];exact mul_ne_zero (by norm_num) (ne_zero a)] <;>ring
  unfold etaShift
  rw [H,gS]
  change G (minus (minus (S a)))/(b:ℂ)^12=w z*G v
  rw [gm,gm,gS]
  change G (minus v)/(a:ℂ)^12/(b:ℂ)^12=_
  rw [gm,div_div,←mul_pow,AB]
  unfold w;rw [neg_pow,show (-1:ℂ)^12=1 by norm_num,one_mul];ring
theorem A_T(z:ℍ):A (T z)=A z:=by
  have E:two (T z)=T (T (two z)):=by ext;rw [two_coe,T_coe,T_coe,T_coe,two_coe];ring
  rw [A,E,gT,gT];rfl
theorem B_T(z:ℍ):B (T z)=etaShift z:=rfl
theorem C_T(z:ℍ):etaShift (T z)=B z:=by
  have E:shifted (T z)=T (half z):=by ext;rw [shifted_coe,T_coe,T_coe,half_coe];ring
  rw [etaShift,E,gT];rfl
#print axioms product
#print axioms A_S
#print axioms B_S
#print axioms C_S
#print axioms C_T
end AdS5CFT4.Localization.VafaWittenEta
