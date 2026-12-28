import AdS5CFT4.SUSY.PPWaveKSEGeneralCount
import AdS5CFT4.SUSY.PPWaveKSEGeneralCartan
/-! In the nonmaximal homogeneous constant B family, every
actual null-gated seed from the measured 16-real subspace
still gives a genuine KSE solution, not only curvature
integrability. BFHP field-equation trace condition is separate. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators
lemma plus_Jsum:Lplus*Jsum=Jsum*Lplus:=by
 unfold Jsum JA JS
 rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,←A_plus,←S_plus]
lemma plus_Jprod:Lplus*Jprod=Jprod*Lplus:=by
 unfold Jprod JA JS
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [←mul_assoc,←A_plus,mul_assoc,←S_plus,←mul_assoc]
lemma clock_null(lam t:ℝ)(v:V32)(h:Lplus*ᵥ v=0):Lplus*ᵥ clock lam t v=0:=by
 have A:Lplus*ᵥ (Jsum*ᵥ v)=0:=by rw [Matrix.mulVec_mulVec,plus_Jsum,←Matrix.mulVec_mulVec,h,Matrix.mulVec_zero]
 have B:Lplus*ᵥ (Jprod*ᵥ v)=0:=by rw [Matrix.mulVec_mulVec,plus_Jprod,←Matrix.mulVec_mulVec,h,Matrix.mulVec_zero]
 unfold clock
 simp only [Matrix.mulVec_add,Matrix.mulVec_smul,h,A,B,smul_zero,zero_add]
lemma K_null(i:Trans)(v:V32)(h:Lplus*ᵥ v=0):K i*ᵥ v=0:=by
 rw [K,plus_tr,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,h,Matrix.mulVec_zero,neg_zero]
lemma A_null(lam:ℝ)(i:Trans)(v:V32)(h:Lplus*ᵥ v=0):A lam i*ᵥ v=0:=by
 have F:Lplus*ᵥ (V i*ᵥ v)=0:=by rw [Matrix.mulVec_mulVec,←V_plus,←Matrix.mulVec_mulVec,h,Matrix.mulVec_zero]
 unfold A Ω
 rw [Matrix.smul_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,K_null _ _ F,smul_zero,smul_zero]
lemma genGrav_null(B:Matrix Trans Trans ℝ)(x:Trans→ℝ)(v:V32)(h:Lplus*ᵥ v=0):
 genGrav B x*ᵥ v=0:=by
 unfold genGrav
 rw [Matrix.sum_mulVec]
 simp_rw [Matrix.smul_mulVec,K_null _ v h,smul_zero,Finset.sum_const_zero]
theorem generic_actual_time(lam t:ℝ)(B:Matrix Trans Trans ℝ)(x:Trans→ℝ)(seed:V32)
 (h:Lplus*ᵥ seed=0)(q:S32):
 HasDerivAt (fun u=>(clock lam u seed) q) (-(genTime lam B x*ᵥ clock lam t seed) q) t:=by
 have H:=clock_along_jet lam t (1:M32) seed q
 rw [one_mul] at H
 simp_rw [Matrix.one_mulVec,Matrix.neg_mulVec,Pi.neg_apply] at H
 unfold genTime
 rw [Matrix.add_mulVec,genGrav_null _ _ _ (clock_null _ _ _ h),add_zero]
 exact H
theorem generic_actual_trans(lam t:ℝ)(seed:V32)(h:Lplus*ᵥ seed=0)(i:Trans)(q:S32):
 HasDerivAt (fun _ :ℝ=>(clock lam t seed) q) (-(A lam i*ᵥ clock lam t seed) q) 0:=by
 rw [A_null _ _ _ (clock_null _ _ _ h),Pi.zero_apply,neg_zero]
 exact hasDerivAt_const _ _
#print axioms clock_null
#print axioms generic_actual_time
#print axioms generic_actual_trans
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
