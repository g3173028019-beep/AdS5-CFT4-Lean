import AdS5CFT4.SUSY.CylinderQuaternionJet
/-! Actual 4d Lorentzian N=4 conformal Killing spinor equation
on R_t×S³_R, using original real ten-dimensional MW gamma
and *one* common left-invariant global sphere spin frame.
Input is the usual conformal supersymmetry twistor system
∇_μ ε=Γ_μ η with ε positive-chiral, η opposite chirality.
The product time frame has its actual zero spin connection. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Cylinder
open Matrix BigOperators Dyon Quaternion
open AdS4CFT3.OneLoop.Frame
open scoped Quaternion
def alphaL(R:ℝ):ℝ:= -1/(2*R)
def alphaR(R:ℝ):ℝ:=1/(2*R)
def epsLeft(R t:ℝ)(u:V32)(_q:H):V32:=wave (alphaL R) t u
def epsRight(R t:ℝ)(v:V32)(q:H):V32:=wave (alphaR R) t (rightLin v q)
def etaLeft(R t:ℝ)(u:V32)(q:H):V32:=alphaL R • (vol*ᵥ epsLeft R t u q)
def etaRight(R t:ℝ)(v:V32)(q:H):V32:=alphaR R • (vol*ᵥ epsRight R t v q)
def trueOmega(R:ℝ)(q:H)(i j k:Fin 3):ℝ:=
 AdS5CFT4.SUSY.Cylinder.spatialInner R (AdS5CFT4.SUSY.Cylinder.atRadius R true j q)
 (tangentProjection q (fderiv ℝ (AdS5CFT4.SUSY.Cylinder.atRadius R true k) q
 (AdS5CFT4.SUSY.Cylinder.atRadius R true i q)))
def trueSpin(R:ℝ)(q:H)(i:Fin 3):M32:=
 (1/4:ℂ) • ∑j:Fin 3,∑k:Fin 3,(trueOmega R q i j k:ℂ) • (sp j*sp k)
lemma true_omega(R:ℝ)(h:R≠0){q:H}(hq:‖q‖=1)(i j k:Fin 3):
 trueOmega R q i j k=R⁻¹*eps i k j:=by
 unfold trueOmega
 simpa [AdS5CFT4.SUSY.Cylinder.frameSign] using AdS5CFT4.SUSY.Cylinder.radius_omega R h true hq i j k
lemma true_spin(R:ℝ)(h:R≠0){q:H}(hq:‖q‖=1)(i:Fin 3):
 trueSpin R q i=(alphaL R:ℂ) • (sp i*vol):=by
 have E: trueSpin R q i=spinConnection R 1 i:=by
  unfold trueSpin spinConnection connectionCore
  simp_rw [true_omega R h hq]
  push_cast
  simp_rw [Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl;intro j hj
  apply Finset.sum_congr rfl;intro k hk
  congr 1
  field_simp [show (R:ℂ)≠0 by exact_mod_cast h] <;>ring
 rw [E,actual_spin_connection R 1 h]
 rfl
def sphereCov(R:ℝ)(F:H→V32)(q:H)(i:Fin 3):V32:=
 fderiv ℝ F q (AdS5CFT4.SUSY.Cylinder.atRadius R true i q)+trueSpin R q i*ᵥ F q
lemma epsRight_form(R t:ℝ)(v:V32):epsRight R t v=rightLin (wave (alphaR R) t v):=by
 funext q
 exact rightLin_wave _ _ _ _
theorem spatial_Left(R t:ℝ)(h:R≠0)(u:V32){q:H}(hq:‖q‖=1)(i:Fin 3):
 sphereCov R (epsLeft R t u) q i=sp i*ᵥ etaLeft R t u q:=by
 unfold sphereCov
 have E:fderiv ℝ (epsLeft R t u) q=0:=by unfold epsLeft;simp
 rw [E]
 simp
 rw [true_spin R h hq,Matrix.smul_mulVec,etaLeft,
 Matrix.mulVec_smul,Matrix.mulVec_mulVec]
 rfl
theorem spatial_Right(R t:ℝ)(h:R≠0)(v:V32){q:H}(hq:‖q‖=1)(i:Fin 3):
 sphereCov R (epsRight R t v) q i=sp i*ᵥ etaRight R t v q:=by
 unfold sphereCov etaRight
 rw [epsRight_form R t v,right_seed_derivative,true_spin R h hq,J,Matrix.neg_mulVec,
  smul_neg,neg_smul,neg_neg,Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
 let w:V32:=(sp i*vol)*ᵥ rightLin (wave (alphaR R) t v) q
 change R⁻¹ • w+alphaL R • w=alphaR R • w
 have E:R⁻¹+alphaL R=alphaR R:=by unfold alphaL alphaR;field_simp [h];ring
 rw [←add_smul,E]
theorem time_Left(R t:ℝ)(u:V32)(q:H)(j:S32):
 HasDerivAt (fun x=>epsLeft R x u q j) ((T*ᵥ etaLeft R t u q) j) t:=by
 unfold etaLeft epsLeft
 rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Pi.smul_apply]
 exact actual_time_Jet _ _ _ _
theorem time_Right(R t:ℝ)(v:V32)(q:H)(j:S32):
 HasDerivAt (fun x=>epsRight R x v q j) ((T*ᵥ etaRight R t v q) j) t:=by
 unfold etaRight epsRight
 rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Pi.smul_apply]
 exact actual_time_Jet _ _ _ _
lemma right_real(v:V32)(Q:majoranaC v=v)(q:H):majoranaC (rightLin v q)=rightLin v q:=by
 change majoranaC (qLift (star q)*ᵥ v)=qLift (star q)*ᵥ v
 rw [qLift_real _,Q]
lemma right_chiral(v:V32)(Q:chirality*ᵥ v=v)(q:H):chirality*ᵥ rightLin v q=rightLin v q:=by
 change chirality*ᵥ (qLift (star q)*ᵥ v)=qLift (star q)*ᵥ v
 rw [Matrix.mulVec_mulVec,show chirality*qLift (star q)=qLift (star q)*chirality from qLift_even _,
 ←Matrix.mulVec_mulVec,Q]
theorem both_real_chiral(R t:ℝ)(v:V32)(Q:majoranaC v=v)(C:chirality*ᵥ v=v)(q:H):
 majoranaC (epsLeft R t v q)=epsLeft R t v q∧chirality*ᵥ epsLeft R t v q=epsLeft R t v q∧
 majoranaC (epsRight R t v q)=epsRight R t v q∧chirality*ᵥ epsRight R t v q=epsRight R t v q:=by
 exact ⟨wave_Majorana _ _ _ Q,wave_chiral _ _ _ C,wave_Majorana _ _ _ (right_real v Q q),wave_chiral _ _ _ (right_chiral v C q)⟩
#print axioms true_spin
#print axioms spatial_Left
#print axioms spatial_Right
#print axioms time_Left
#print axioms time_Right
#print axioms both_real_chiral
end AdS5CFT4.SUSY.IIBSpin.Cylinder
