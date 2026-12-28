import AdS5CFT4.SUSY.LatitudeChiral
/-! Literal 10d Clifford labels for the Lorentzian planar
surface defect: transverse spacelike Γ₂,Γ₃ and the two internal
scalar labels Γ₈,Γ₉. Tangential directions are Γ₁ and Γ₀.
This is dimensional-reduction spin algebra acting on the
physical 4d SYM fermions, not six additional spacetime coords.
Source Gomis–Matsuura arXiv:0704.1657 App.A.4–A.9. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY

def sg(i:Fin 6):M32:=
 if i=0 then GA 2 else if i=1 then GA 3 else if i=2 then GS 3 else if i=3 then GS 4 else if i=4 then GA 1 else GA 0
abbrev X:M32:=sg 0
abbrev Y:M32:=sg 1
abbrev U:M32:=sg 2
abbrev V:M32:=sg 3
abbrev D:M32:=sg 4
abbrev T:M32:=sg 5
theorem sg_cliff(i j:Fin 6):sg i*sg j+sg j*sg i=
 if i=j then (if i=5 then (-2:ℂ) else 2) • (1:M32) else 0:=by
 fin_cases i <;>fin_cases j <;>simp [sg,aCliff,sCliff,crossCliff] <;>rw [add_comm,crossCliff]
lemma sg_sq(i:Fin 6)(h:i≠5):sg i*sg i=1:=by
 have E:=sg_cliff i i
 rw [if_pos rfl,if_neg h] at E
 ext a b
 have J:=congrArg (fun X:M32=>X a b) E
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at J
 linear_combination J/2
lemma sg_anti(i j:Fin 6)(h:i≠j):sg i*sg j= -(sg j*sg i):=by
 have E:=sg_cliff i j
 rw [if_neg h] at E
 exact eq_neg_of_add_eq_zero_left E
lemma sg_real(i:Fin 6):realOperator (sg i):=by
 fin_cases i <;>simp only [sg]
 · exact Majorana_Clifford (Sum.inl 2)
 · exact Majorana_Clifford (Sum.inl 3)
 · exact Majorana_Clifford (Sum.inr 3)
 · exact Majorana_Clifford (Sum.inr 4)
 · exact Majorana_Clifford (Sum.inl 1)
 · exact Majorana_Clifford (Sum.inl 0)

def gwH:M32:=X*Y*U*V
lemma XU_H:(X*U)*gwH=Y*V:=by
 unfold gwH
 calc
  _=X*(U*X)*Y*U*V:=by noncomm_ring
  _= -((X*X)*U*Y*U*V):=by rw [sg_anti 2 0 (by decide)];noncomm_ring
  _= -(U*Y*U*V):=by rw [sg_sq 0 (by decide),one_mul]
  _=Y*(U*U)*V:=by rw [sg_anti 2 1 (by decide)];noncomm_ring
  _=_:=by rw [sg_sq 2 (by decide),mul_one]
lemma XV_H:(X*V)*gwH= -(Y*U):=by
 unfold gwH
 calc
  _=X*(V*X)*Y*U*V:=by noncomm_ring
  _= -((X*X)*V*Y*U*V):=by rw [sg_anti 3 0 (by decide)];noncomm_ring
  _= -(V*Y*U*V):=by rw [sg_sq 0 (by decide),one_mul]
  _=Y*(V*U)*V:=by rw [sg_anti 3 1 (by decide)];noncomm_ring
  _= -(Y*U)*(V*V):=by rw [sg_anti 3 2 (by decide)];noncomm_ring
  _=_:=by rw [sg_sq 3 (by decide),mul_one]

def gradPref(a b:ℝ):M32:=(a:ℂ) • (X*U)+(b:ℂ) • (X*V)
def gradMatrix(a b:ℝ):M32:=(a:ℂ) • (X*U+Y*V)+(b:ℂ) • (X*V-Y*U)
theorem grad_factor(a b:ℝ):gradMatrix a b=gradPref a b*(1+gwH):=by
 rw [gradMatrix,gradPref,add_mul,smul_mul_assoc,smul_mul_assoc,mul_add,mul_add,
  mul_one,mul_one,XU_H,XV_H,sub_eq_add_neg]
lemma XU_square:(X*U)*(X*U)= -1:=by
 rw [show (X*U)*(X*U)=X*(U*X)*U by noncomm_ring,sg_anti 2 0 (by decide),mul_neg,neg_mul,
   show X*(X*U)*U=(X*X)*(U*U) by noncomm_ring,sg_sq 0 (by decide),sg_sq 2 (by decide),mul_one]
lemma XV_square:(X*V)*(X*V)= -1:=by
 rw [show (X*V)*(X*V)=X*(V*X)*V by noncomm_ring,sg_anti 3 0 (by decide),mul_neg,neg_mul,
   show X*(X*V)*V=(X*X)*(V*V) by noncomm_ring,sg_sq 0 (by decide),sg_sq 3 (by decide),mul_one]
lemma XU_XV:(X*U)*(X*V)= -(U*V):=by
 rw [show (X*U)*(X*V)=X*(U*X)*V by noncomm_ring,sg_anti 2 0 (by decide),mul_neg,neg_mul,
   ←mul_assoc,sg_sq 0 (by decide),one_mul]
lemma XV_XU:(X*V)*(X*U)=U*V:=by
 rw [show (X*V)*(X*U)=X*(V*X)*U by noncomm_ring,sg_anti 3 0 (by decide),mul_neg,neg_mul,
    ←mul_assoc,sg_sq 0 (by decide),one_mul,sg_anti 3 2 (by decide),neg_neg]
lemma gradPref_sq(a b:ℝ):gradPref a b*gradPref a b=
 -((a^2+b^2:ℝ):ℂ) • (1:M32):=by
 unfold gradPref
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,XU_square,XV_square,XU_XV,XV_XU]
 push_cast
 module
lemma gradPref_inj(a b:ℝ)(h:0<a^2+b^2):Function.Injective (fun v:V32=>gradPref a b *ᵥ v):=by
 intro u v E
 have J:=congrArg (fun w:V32=>gradPref a b *ᵥ w) E
 rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,gradPref_sq,Matrix.smul_mulVec,Matrix.smul_mulVec,
     Matrix.one_mulVec,Matrix.one_mulVec] at J
 have E0: -((a^2+b^2:ℝ):ℂ)≠0:=neg_ne_zero.mpr (by exact_mod_cast h.ne')
 have K:=congrArg (fun w:V32=>(-((a^2+b^2:ℝ):ℂ))⁻¹ • w) J
 simpa only [smul_smul,inv_mul_cancel₀ E0,one_smul] using K
theorem poincare_gradient_iff(a b:ℝ)(h:0<a^2+b^2)(v:V32):
 gradMatrix a b *ᵥ v=0 ↔gwH *ᵥ v= -v:=by
 rw [grad_factor,←Matrix.mulVec_mulVec]
 constructor
 · intro E
   have F:=gradPref_inj a b h (show gradPref a b *ᵥ ((1+gwH) *ᵥ v)=gradPref a b *ᵥ 0 by rw [E,Matrix.mulVec_zero])
   rw [Matrix.add_mulVec,Matrix.one_mulVec] at F
   exact eq_neg_of_add_eq_zero_right F
 · intro E
   rw [Matrix.add_mulVec,Matrix.one_mulVec,E,add_neg_cancel,Matrix.mulVec_zero]
#print axioms grad_factor
#print axioms gradPref_sq
#print axioms poincare_gradient_iff
end AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
