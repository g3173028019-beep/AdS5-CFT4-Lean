import AdS5CFT4.SUSY.CylinderSpinCurvature
/-! Selected universal local twistor-equation prolongation.
Input: an actual C² CKS jet satisfying the mixed time-space
integrability equation and spatial spin-curvature equation.
These are explicitly stated, not assumed already solved;
the independently checked curvature forces the auxiliary
first derivative. No classification/global uniqueness claim. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Cylinder
open Matrix BigOperators Dyon Quaternion
open AdS4CFT3.OneLoop.Frame
open scoped Quaternion
def pair01:M32:=sp 0*sp 1
lemma pair01sq:pair01*pair01= -(1:M32):=by
 unfold pair01
 calc
  _=sp 0*(sp 1*sp 0)*sp 1:=by noncomm_ring
  _= -((sp 0*sp 0)*(sp 1*sp 1)):=by rw [sp_anti 1 0 (by decide)];noncomm_ring
  _=_:=by rw [sp_sq,sp_sq,one_mul]
lemma sqNeg_inj(A:M32)(H:A*A= -(1:M32)):Function.Injective (fun u:V32=>A*ᵥ u):=by
 intro u v E
 have F:=congrArg (fun w:V32=>A*ᵥ w) E
 simp only [Matrix.mulVec_mulVec,H,Matrix.neg_mulVec,Matrix.one_mulVec,neg_inj] at F
 exact F
lemma mixed_aux(i:Fin 3)(d b:V32)(H:T*ᵥ b=sp i*ᵥ d):
 b= -((T*sp i)*ᵥ d):=by
 have E:=congrArg (fun x:V32=>T*ᵥ x) H
 rw [Matrix.mulVec_mulVec,T_sq,Matrix.neg_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec] at E
 exact (neg_eq_iff_eq_neg.mp E)
lemma pair_T:T*pair01=pair01*T:=by
 unfold pair01
 rw [←mul_assoc,T_anti,neg_mul,mul_assoc,T_anti,mul_neg,neg_neg,←mul_assoc]
lemma mixed_curv_read(d:V32)(b:Fin 3→V32)(H:∀i,T*ᵥ b i=sp i*ᵥ d):
 sp 1*ᵥ b 0-sp 0*ᵥ b 1=(-2:ℂ) • (pair01*ᵥ (T*ᵥ d)):=by
 rw [mixed_aux 0 d _ (H 0),mixed_aux 1 d _ (H 1),Matrix.mulVec_neg,Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
 have E:sp 1*(T*sp 0)=pair01*T:=by
  rw [←mul_assoc,show sp 1*T= -(T*sp 1) by rw [T_anti 1,neg_neg],neg_mul,mul_assoc,
   sp_anti 1 0 (by decide),mul_neg,neg_neg,←pair01,pair_T]
 have F:sp 0*(T*sp 1)= -(pair01*T):=by
  rw [←mul_assoc,show sp 0*T= -(T*sp 0) by rw [T_anti 0,neg_neg],neg_mul,mul_assoc,←pair01,pair_T]
 rw [E,F,Matrix.neg_mulVec,neg_neg,←Matrix.mulVec_mulVec]
 module
theorem forced_auxiliary_derivatives(R:ℝ)(h:R≠0){q:H}(hq:‖q‖=1)
 (ε d:V32)(b:Fin 3→V32)(mixed:∀i,T*ᵥ b i=sp i*ᵥ d)
 (curv:curvature01 R q*ᵥ ε=sp 1*ᵥ b 0-sp 0*ᵥ b 1):
 d=((1/(4*R^2):ℝ):ℂ) • (T*ᵥ ε)∧
 ∀i,b i= -(((1/(4*R^2):ℝ):ℂ) • (sp i*ᵥ ε)):=by
 let κ:ℂ:=((1/(2*R^2):ℝ):ℂ)
 let c:ℂ:=((1/(4*R^2):ℝ):ℂ)
 have k2:κ/2=c:=by dsimp [κ,c];push_cast;ring
 have E:=curv
 rw [actual_curvature01 R h hq,Matrix.smul_mulVec,mixed_curv_read d b mixed] at E
 change κ • (pair01*ᵥ ε)=(-2:ℂ) • (pair01*ᵥ (T*ᵥ d)) at E
 have F:pair01*ᵥ (κ • ε)=pair01*ᵥ ((-2:ℂ) • (T*ᵥ d)):=by
  rw [Matrix.mulVec_smul,Matrix.mulVec_smul,E]
 have G:=sqNeg_inj pair01 pair01sq F
 have H:T*ᵥ d= -c • ε:=by
  calc
   _=(-1/2:ℂ) • ((-2:ℂ) • (T*ᵥ d)):=by module
   _=(-1/2:ℂ) • (κ • ε):=by rw [←G]
   _=_:=by rw [smul_smul,show (-1/2:ℂ)*κ= -(κ/2) by ring,k2]
 have J:d=c • (T*ᵥ ε):=by
  apply sqNeg_inj T T_sq
  change T*ᵥ d=T*ᵥ (c • (T*ᵥ ε))
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,T_sq,Matrix.neg_mulVec,Matrix.one_mulVec,H,neg_smul,smul_neg]
 refine ⟨J,?_⟩
 intro i
 rw [mixed_aux i _ _ (mixed i),J,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
 have K:T*sp i*T=sp i:=by rw [mul_assoc,show sp i*T= -(T*sp i) by rw [T_anti i,neg_neg],mul_neg,←mul_assoc,T_sq,neg_mul,one_mul,neg_neg]
 rw [K]
theorem forced_time_frequency(R:ℝ)(h:R≠0){q:H}(hq:‖q‖=1)
 (ε d dd:V32)(b:Fin 3→V32)(mixed:∀i,T*ᵥ b i=sp i*ᵥ d)
 (curv:curvature01 R q*ᵥ ε=sp 1*ᵥ b 0-sp 0*ᵥ b 1)(timeEq:dd=T*ᵥ d):
 dd= -(((1/(4*R^2):ℝ):ℂ) • ε):=by
 rw [timeEq,(forced_auxiliary_derivatives R h hq ε d b mixed curv).1,
 Matrix.mulVec_smul,Matrix.mulVec_mulVec,T_sq,Matrix.neg_mulVec,Matrix.one_mulVec,smul_neg]
#print axioms forced_auxiliary_derivatives
#print axioms forced_time_frequency
end AdS5CFT4.SUSY.IIBSpin.Cylinder
