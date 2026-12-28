import AdS5CFT4.SUSY.F1GSRR
/-! Straight physical AdS₂ operator from the genuine pulled-back
spin connection and previously proved normalised RR contraction.
The variables dt,dz are actual partial derivatives when supplied
by a field; no scalar mass eigenvalue is assumed. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.F1GS

def G0:M16:=aK (gLower 0)
def R:M16:=aK rGamma
def P:M16:=Complex.I • G0
lemma R2:R*R=1:=by rw [R,aK_mul,r_square,aK_one]
lemma G02:G0*G0= -1:=by
 rw [G0,aK_mul,r0_diag,←neg_one_smul ℂ (1:M),aK_smul,aK_one,neg_one_smul]
lemma GR:f1J=G0*R:=by rw [f1J,G0,R,aK_mul]
lemma RG:R*G0= -(G0*R):=by
 rw [R,G0,aK_mul,aK_mul,r0_anti,←neg_one_smul ℂ _,aK_smul,neg_one_smul]
lemma GJ:G0*f1J= -R:=by rw [GR,←mul_assoc,G02,neg_mul,one_mul]
lemma RJ:R*f1J= -G0:=by rw [GR,←mul_assoc,RG,neg_mul,mul_assoc,R2,mul_one]
lemma P_sq:P*P=1:=by
 rw [P,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,G02,neg_one_smul,neg_neg]
lemma P_anti_R:P*R= -(R*P):=by rw [P,smul_mul_assoc,mul_smul_comm,RG,smul_neg,neg_neg]

/-- Actual scalar weights when the inverse diagonal
worldsheet metric multiplies the f1gamma pullback. -/
theorem gamma_inverse_weights{L z:ℝ}(hL:0<L)(hz:0<z):
 (-(z/L)^2)*(L/z)= -(z/L) ∧ (z/L)^2*(L/z)=z/L:=by
 have H:(z/L)^2*(L/z)=z/L:=by field_simp [hL.ne',hz.ne'] <;>ring
 exact ⟨by rw [neg_mul,H],H⟩

/-- θ¹=θ² gauge, reduced by positive Weyl chirality. The spin
connection is the independently derived torsion-free AdS connection.
The RR term is exactly gs_mass_chiral. -/
def gsOp(L z:ℝ)(v dt dz:V16):V16:=
 (-((z/L:ℝ):ℂ)) • (G0 *ᵥ (dt+aK (conn z 0) *ᵥ v))+
 ((z/L:ℝ):ℂ) • (R *ᵥ (dz+aK (conn z rid) *ᵥ v))+
 (Complex.I/(L:ℂ)) • (f1J *ᵥ v)
theorem gs_operator_read{L z:ℝ}(hL:0<L)(hz:0<z)(v dt dz:V16):
 gsOp L z v dt dz=
 (-((z/L:ℝ):ℂ)) • (G0 *ᵥ dt)+((z/L:ℝ):ℂ) • (R *ᵥ dz)-
 (1/(2*(L:ℂ))) • (R *ᵥ v)+(Complex.I/(L:ℂ)) • (f1J *ᵥ v):=by
 have E:(-((z/L:ℝ):ℂ))*(-1/(2*(z:ℂ)))*(-1)= -(1/(2*(L:ℂ))):=by
  push_cast
  field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne',show (z:ℂ)≠0 by exact_mod_cast hz.ne']
  <;>ring
 unfold gsOp
 rw [conn_boundary z 0 (by decide),conn_radial,aK_smul,aK_zero,Matrix.zero_mulVec,add_zero,
    Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
    show aK (gLower 0*rGamma)=f1J from rfl,GJ,Matrix.neg_mulVec]
 calc
  _=(-((z/L:ℝ):ℂ)) • (G0 *ᵥ dt)+((z/L:ℝ):ℂ) • (R *ᵥ dz)+
   (((-((z/L:ℝ):ℂ))*(-1/(2*(z:ℂ)))*(-1))) • (R *ᵥ v)+(Complex.I/(L:ℂ)) • (f1J *ᵥ v):=by module
  _=_:=by rw [E];module

theorem gs_radial_contracted{L z:ℝ}(hL:0<L)(hz:0<z)(v dz:V16):
 R *ᵥ gsOp L z v 0 dz=(1/(L:ℂ)) • ((z:ℂ) • dz-(1/2:ℂ) • v-P *ᵥ v):=by
 rw [gs_operator_read hL hz,Matrix.mulVec_zero,smul_zero,zero_add]
 simp only [Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,R2,Matrix.one_mulVec,RJ,
  Matrix.neg_mulVec,P,Matrix.smul_mulVec]
 change ((z/L:ℝ):ℂ) • dz-(1/(2*(L:ℂ))) • v+(Complex.I/(L:ℂ)) • (-(G0 *ᵥ v))=_
 rw [Complex.ofReal_div]
 have E:1/(2*(L:ℂ))=(1/(L:ℂ))*(1/2):=by field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne']
 rw [E]
 module

theorem gs_radial_equation{L z:ℝ}(hL:0<L)(hz:0<z)(v dz:V16):
 gsOp L z v 0 dz=0↔(z:ℂ) • dz=(1/2:ℂ) • v+P *ᵥ v:=by
 have h:(1/(L:ℂ))≠0:=one_div_ne_zero (by exact_mod_cast hL.ne')
 have inj:Function.Injective (fun v:V16=>R *ᵥ v):=by
  intro x y E
  have H:=congrArg (fun w:V16=>R *ᵥ w) E
  rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,R2,Matrix.one_mulVec,Matrix.one_mulVec] at H
 rw [←inj.eq_iff,Matrix.mulVec_zero,gs_radial_contracted hL hz,smul_eq_zero]
 constructor
 · rintro (h0|H)
   · exact False.elim (h h0)
   · have E:=sub_eq_zero.mp H
     rw [sub_eq_iff_eq_add] at E
     rw [E,add_comm]
 · intro H
   right;rw [H,add_comm,add_sub_cancel_right,sub_self]

#print axioms gamma_inverse_weights
#print axioms gs_operator_read
#print axioms gs_radial_equation
end AdS5CFT4.SUSY.IIBSpin.F1GS
