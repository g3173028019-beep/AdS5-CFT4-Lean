import AdS5CFT4.SUSY.HooftLineSUSYClifford
import AdS5CFT4.SUSY.HooftLineColor
/-! Actual classical conformal gaugino variation on the punctured
Cartan half-BPS magnetic pole. The inherited −2Φ Γ_H η term
is essential. With the same real MW projector as the magnetic
Bogomolny equation, both P and opposite-chirality S seeds
survive; local condition at every time is necessary and sufficient.
No bubbling, localized delta products or quantum line theory. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.HooftLine
open Dyon
open AdS5CFT4.SUSY.HooftLine (scalarEigen)
def residue(p:ℤ)(r:ℝ):ℝ:=(p:ℝ)/(2*r^2)
def sourceP(p:ℤ)(r u φ:ℝ):M32:=(residue p r:ℂ) • magneticSpin u φ
def sourceS(p:ℤ)(r t u φ:ℝ):M32:=
 sourceP p r u φ*((t:ℂ) • T+(r:ℂ) • Nslash u φ)-(2*(scalarEigen p r:ℂ)) • H
theorem P_factor(p:ℤ)(r u φ:ℝ):
 sourceP p r u φ=(-(residue p r:ℂ)) • (Nslash u φ*H*(1-P)):=by
 rw [sourceP,actual_magnetic_factor,smul_neg,neg_smul]
lemma project_T:(1-P)*T=T*(1-P):=by simp [sub_mul,mul_sub,P_T_comm]
lemma project_N(u φ:ℝ):(1-P)*Nslash u φ=Nslash u φ*(1+P):=by
 rw [sub_mul,mul_add,one_mul,mul_one,P_N_anti,sub_neg_eq_add]
lemma NH_T(u φ:ℝ):(Nslash u φ*H*(1-P))*T=(Nslash u φ*H*T)*(1-P):=by
 rw [mul_assoc,project_T,←mul_assoc]
lemma NH_N{u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):
 (Nslash u φ*H*(1-P))*Nslash u φ= -H*(1+P):=by
 rw [mul_assoc,project_N,←mul_assoc,N_H_N hu hv]
lemma pole_relation(p:ℤ){r:ℝ}(hr:r≠0):
 (scalarEigen p r:ℂ)=(residue p r:ℂ)*(r:ℂ):=by
 unfold scalarEigen residue
 push_cast
 have R:(r:ℂ)≠0:=by exact_mod_cast hr
 field_simp [R] <;>ring
theorem S_factor(p:ℤ){r u:ℝ}(hr:r≠0)(hu:0<u)(hv:u<1)(φ t:ℝ):
 sourceS p r t u φ=(-(residue p r:ℂ)) • (((t:ℂ) • (Nslash u φ*H*T)+(r:ℂ) • H)*(1-P)):=by
 rw [sourceS,P_factor,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,NH_T,NH_N hu hv,pole_relation p hr]
 simp only [add_mul,smul_mul_assoc,mul_add,mul_sub,mul_one,neg_mul,smul_add,smul_sub,smul_neg,smul_smul]
 module
def variation(p:ℤ)(r t u φ:ℝ)(ε η:V32):V32:=
 sourceP p r u φ*ᵥ ε+sourceS p r t u φ*ᵥ η
lemma project_zero(v:V32):(1-P)*ᵥ v=0↔P*ᵥ v=v:=by
 rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero,eq_comm]
lemma residue_ne(p:ℤ)(hp:p≠0){r:ℝ}(hr:r≠0):(residue p r:ℂ)≠0:=by
 unfold residue
 push_cast
 exact div_ne_zero (by exact_mod_cast hp) (mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast hr)))
lemma NH_left_inv{u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):
 (H*Nslash u φ)*(Nslash u φ*H)=1:=by
 rw [mul_assoc,←mul_assoc (Nslash u φ),N_sq hu hv,one_mul,spaceSq 4 (by decide)]
lemma NHT_left_inv{u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):
 (-T*H*Nslash u φ)*(Nslash u φ*H*T)=1:=by
 calc
  _=(-T)*(H*Nslash u φ*(Nslash u φ*H))*T:=by noncomm_ring
  _=1:=by rw [NH_left_inv hu hv, mul_one,neg_mul,dg_sq 0,if_pos rfl,neg_neg]
lemma actual_P_kernel(p:ℤ)(hp:p≠0){r u:ℝ}(hr:r≠0)(hu:0<u)(hv:u<1)(φ:ℝ)(v:V32):
 sourceP p r u φ*ᵥ v=0↔P*ᵥ v=v:=by
 rw [P_factor,Matrix.smul_mulVec,←Matrix.mulVec_mulVec]
 constructor
 · intro h
   have Q: (Nslash u φ*H)*ᵥ ((1-P)*ᵥ v)=0:=
     (smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (residue_ne p hp hr))
   have J:=congrArg (fun w:V32=>(H*Nslash u φ)*ᵥ w) Q
   rw [Matrix.mulVec_mulVec,NH_left_inv hu hv,Matrix.one_mulVec,Matrix.mulVec_zero] at J
   exact (project_zero v).mp J
 · intro h;rw [(project_zero v).mpr h,Matrix.mulVec_zero,smul_zero]
lemma S_diff(p:ℤ){r u:ℝ}(hr:r≠0)(hu:0<u)(hv:u<1)(φ:ℝ):
 sourceS p r 1 u φ-sourceS p r 0 u φ=
 (-(residue p r:ℂ)) • ((Nslash u φ*H*T)*(1-P)):=by
 rw [S_factor p hr hu hv φ 1,S_factor p hr hu hv φ 0]
 simp only [Complex.ofReal_one,Complex.ofReal_zero,one_smul,zero_smul,zero_add,add_mul,smul_add]
 module
theorem actual_preserved(p:ℤ)(hp:p≠0){r u:ℝ}(hr:r≠0)(hu:0<u)(hv:u<1)(φ:ℝ)(ε η:V32):
 (∀t:ℝ,variation p r t u φ ε η=0)↔P*ᵥ ε=ε∧P*ᵥ η=η:=by
 constructor
 · intro h
   have h0:=h 0
   have h1:=h 1
   unfold variation at h0 h1
   have D:sourceS p r 1 u φ*ᵥ η=sourceS p r 0 u φ*ᵥ η:=add_left_cancel (h1.trans h0.symm)
   have E:(sourceS p r 1 u φ-sourceS p r 0 u φ)*ᵥ η=0:=by rw [Matrix.sub_mulVec,D,sub_self]
   rw [S_diff p hr hu hv,Matrix.smul_mulVec,←Matrix.mulVec_mulVec] at E
   have Q: (Nslash u φ*H*T)*ᵥ ((1-P)*ᵥ η)=0:=
     (smul_eq_zero.mp E).resolve_left (neg_ne_zero.mpr (residue_ne p hp hr))
   have J:=congrArg (fun w:V32=>(-T*H*Nslash u φ)*ᵥ w) Q
   rw [Matrix.mulVec_mulVec,NHT_left_inv hu hv,Matrix.one_mulVec,Matrix.mulVec_zero] at J
   rw [S_factor p hr hu hv,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,J,Matrix.mulVec_zero,smul_zero,add_zero] at h0
   exact ⟨(actual_P_kernel p hp hr hu hv φ ε).mp h0,(project_zero η).mp J⟩
 · intro h t
   unfold variation
   rw [(actual_P_kernel p hp hr hu hv φ ε).mpr h.1,S_factor p hr hu hv,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,
     (project_zero η).mpr h.2,Matrix.mulVec_zero,smul_zero,add_zero]
/-- The real time gamma is an invertible map between actual opposite
Weyl seed spaces and commutes with the magnetic half projector. -/
theorem opposite_weyl_seed(v:V32)(hc:chirality*ᵥ v=v)(hm:majoranaC v=v)(hp:P*ᵥ v=v):
 chirality*ᵥ (T*ᵥ v)= -(T*ᵥ v)∧majoranaC (T*ᵥ v)=T*ᵥ v∧P*ᵥ (T*ᵥ v)=T*ᵥ v∧T*ᵥ (T*ᵥ v)= -v:=by
 refine ⟨?_,?_,?_,?_⟩
 · rw [Matrix.mulVec_mulVec,dg_chiral 0,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,hc]
 · rw [dg_real 0,hm]
 · rw [Matrix.mulVec_mulVec,P_T_comm,←Matrix.mulVec_mulVec,hp]
 · rw [Matrix.mulVec_mulVec,dg_sq 0,if_pos rfl,Matrix.neg_mulVec,Matrix.one_mulVec]
#print axioms P_factor
#print axioms S_factor
#print axioms actual_preserved
#print axioms opposite_weyl_seed
end AdS5CFT4.SUSY.IIBSpin.HooftLine
