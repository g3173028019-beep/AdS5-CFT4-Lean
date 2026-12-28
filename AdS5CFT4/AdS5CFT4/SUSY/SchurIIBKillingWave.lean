import AdS5CFT4.SUSY.SchurIIBKillingConnection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Actual AdS5 Poincaré-patch Killing spinors. For spacelike radial
rGamma, its two projectors split arbitrary four-component complex
initial data. The + branch carries the x-dependent conformal part,
the − branch is the x-independent Poincaré part. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin
abbrev Boundary:=Fin 4→ℝ
def pPlus(a:V4):V4:=(1/2:ℝ) • (a+rGamma *ᵥ a)
def pMinus(a:V4):V4:=(1/2:ℝ) • (a-rGamma *ᵥ a)
theorem pSum(a:V4):pPlus a+pMinus a=a:=by unfold pPlus pMinus;module
theorem pPlus_eig(a:V4):rGamma *ᵥ pPlus a=pPlus a:=by
 unfold pPlus
 rw [Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_mulVec,r_square,Matrix.one_mulVec,add_comm]
theorem pMinus_eig(a:V4):rGamma *ᵥ pMinus a= -pMinus a:=by
 unfold pMinus
 rw [Matrix.mulVec_smul,Matrix.mulVec_sub,Matrix.mulVec_mulVec,r_square,Matrix.one_mulVec,←smul_neg,neg_sub]
lemma boundary_ne (i:Fin 4):i.castSucc≠rid:=by exact Fin.castSucc_ne_last i
def bx(x:Boundary)(a:V4):V4:=∑i,x i • (gLower i.castSucc *ᵥ a)
lemma flip_action(i:Fin 4)(a:V4)(ha:rGamma *ᵥ a=a):
 rGamma *ᵥ (gLower i.castSucc *ᵥ a)= -(gLower i.castSucc *ᵥ a):=by
 have E:rGamma*gLower i.castSucc= -(gLower i.castSucc*rGamma):=by rw [lower_anticomm _ (boundary_ne i),neg_neg]
 rw [Matrix.mulVec_mulVec,E,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,ha]
lemma bx_flip(x:Boundary)(a:V4)(ha:rGamma *ᵥ a=a):rGamma *ᵥ bx x a= -bx x a:=by
 unfold bx
 simp [Matrix.mulVec_sum,Matrix.mulVec_smul,flip_action _ a ha,smul_neg,Finset.sum_neg_distrib]
def wave(a b:V4)(x:Boundary)(z:ℝ):V4:=
 (z^(1/2:ℝ):ℝ) • a+(z^(-1/2:ℝ):ℝ) • (b+bx x a)
def dRad(a b:V4)(x:Boundary)(z:ℝ):V4:=
 ((1/2:ℝ)*z^((1/2:ℝ)-1)) • a+((-1/2:ℝ)*z^((-1/2:ℝ)-1)) • (b+bx x a)
theorem actual_radial_derivative(a b:V4)(x:Boundary){z:ℝ}(h:0<z):
 HasDerivAt (wave a b x) (dRad a b x z) z:=by
 unfold wave dRad
 exact ((Real.hasDerivAt_rpow_const (Or.inl h.ne')).smul_const a).add
    ((Real.hasDerivAt_rpow_const (Or.inl h.ne')).smul_const (b+bx x a))
def eaxis(i:Fin 4):Boundary:=fun j=>if j=i then 1 else 0
lemma bx_shift(x:Boundary)(i:Fin 4)(a:V4)(t:ℝ):
 bx (x+t • eaxis i) a=bx x a+t • (gLower i.castSucc *ᵥ a):=by
 simp [bx,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,Finset.sum_add_distrib,
  eaxis,mul_ite,ite_smul]
theorem actual_boundary_derivative(a b:V4)(x:Boundary)(z:ℝ)(i:Fin 4):
 HasDerivAt (fun t:ℝ=>wave a b (x+t • eaxis i) z)
 ((z^(-1/2:ℝ):ℝ) • (gLower i.castSucc *ᵥ a)) 0:=by
 have H(t:ℝ):wave a b (x+t • eaxis i) z=
    wave a b x z+t • ((z^(-1/2:ℝ):ℝ) • (gLower i.castSucc *ᵥ a)):=by
  rw [wave,wave,bx_shift]
  module
 simp_rw [H]
 let v:V4:=(z^(-1/2:ℝ):ℝ) • (gLower i.castSucc *ᵥ a)
 have D:HasDerivAt (fun t:ℝ=>t • v) v 0:=by
  simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const v
 exact D.const_add (wave a b x z)
lemma rq{z:ℝ}(h:0<z)(d:ℝ):(1/z)*z^d=z^(d-1):=by
 rw [one_div,←Real.rpow_neg_one,←Real.rpow_add h]
 congr 1;ring
theorem radial_eq(a b:V4)(x:Boundary){z:ℝ}(h:0<z)
 (ha:rGamma *ᵥ a=a)(hb:rGamma *ᵥ b= -b):
 dRad a b x z=(1/(2*z):ℝ) • (rGamma *ᵥ wave a b x z):=by
 rw [wave,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_add,ha,hb,bx_flip x a ha,←neg_add]
 rw [smul_add]
 simp only [smul_neg,smul_smul]
 have E(d:ℝ):(1/(2*z))*z^d=(1/2)*z^(d-1):=by rw [←rq h];ring
 rw [E,E,dRad]
 rw [show (-1/2:ℝ)*z^((-1/2:ℝ)-1)= -((1/2:ℝ)*z^((-1/2:ℝ)-1)) by ring,neg_smul]
theorem boundary_eq(a b:V4)(x:Boundary){z:ℝ}(h:0<z)(i:Fin 4)
 (ha:rGamma *ᵥ a=a)(hb:rGamma *ᵥ b= -b):
 (z^(-1/2:ℝ):ℝ) • (gLower i.castSucc *ᵥ a)=
 (1/(2*z):ℝ) • (gLower i.castSucc *ᵥ (wave a b x z+rGamma *ᵥ wave a b x z)):=by
 have E:wave a b x z+rGamma *ᵥ wave a b x z=(2*z^(1/2:ℝ):ℝ) • a:=by
  rw [wave,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_add,ha,hb,bx_flip x a ha,←neg_add]
  module
 rw [E,Matrix.mulVec_smul,smul_smul]
 have Q:((1/(2*z))* (2*z^(1/2:ℝ)))=z^(-1/2:ℝ):=by
  have H:((1/(2*z))*2)=(1/z):=by field_simp [h.ne'] <;>ring
  rw [←mul_assoc,H,rq h];congr 1;ring
 rw [Q]
/-- Evaluation at the regular basepoint gives all four complex AdS
initial data, not a list of presumed independent spinors. -/
theorem full_initial(a:V4):wave (pPlus a) (pMinus a) 0 1=a:=by
 simp [wave,bx,pSum]
#print axioms actual_radial_derivative
#print axioms actual_boundary_derivative
#print axioms radial_eq
#print axioms boundary_eq
#print axioms full_initial
end AdS5CFT4.SUSY.IIBSpin
