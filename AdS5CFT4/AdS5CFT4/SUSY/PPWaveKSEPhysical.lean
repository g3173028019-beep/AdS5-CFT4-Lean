import AdS5CFT4.SUSY.PPWaveKSEClock
import AdS5CFT4.SUSY.PPWaveKSECartan
import AdS5CFT4.SUSY.PPWaveKSEFlux
/-! Genuine local maximally supersymmetric IIB pp-wave solution
of the original source gravitino equations. Constant axion-
dilaton and only self-dual five-form flux; dilatino variation
vanishes for this source input. Two real positive MW spinors
are packaged as one complex positive-Weyl field. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators Dyon Finset
def shiftAxis(x:Trans→ℝ)(i:Trans)(t:ℝ):Trans→ℝ:=fun j=>x j+(if i=j then t else 0)
lemma X_shift(lam:ℝ)(x:Trans→ℝ)(i:Trans)(t:ℝ):
 Xmat lam (shiftAxis x i t)=Xmat lam x+(t:ℂ) • A lam i:=by
 unfold Xmat shiftAxis
 push_cast
 simp [add_smul,Finset.sum_add_distrib,ite_smul,eq_comm]
lemma P_shift(lam:ℝ)(x:Trans→ℝ)(i:Trans)(t:ℝ):
 Pmat lam (shiftAxis x i t)=Pmat lam x-(t:ℂ) • A lam i:=by
 rw [Pmat,X_shift,Pmat];abel
def wave(lam:ℝ)(x:Trans→ℝ)(u v:ℝ)(ψ:V32):V32:=Pmat lam x*ᵥ clock lam u ψ
lemma wave_chiral(lam:ℝ)(x:Trans→ℝ)(u v:ℝ)(ψ:V32)(h:chirality*ᵥ ψ=ψ):
 chirality*ᵥ wave lam x u v ψ=wave lam x u v ψ:=by
 rw [wave,Matrix.mulVec_mulVec,show chirality*Pmat lam x=Pmat lam x*chirality from P_even lam x,
 ←Matrix.mulVec_mulVec,clock_even lam u ψ h]
lemma wave_origin(lam:ℝ)(ψ:V32):wave lam 0 0 0 ψ=ψ:=by simp [wave,clock_zero,Pmat,Xmat]
def physicalTime(lam:ℝ)(x:Trans→ℝ):M32:=spinCartan lam x ⟨1,0,0⟩+Complex.I • sourceFluxU lam
def physicalTrans(lam:ℝ)(x:Trans→ℝ)(i:Trans):M32:=
 spinCartan lam x ⟨0,0,fun j=>if i=j then 1 else 0⟩+Complex.I • sourceFluxI lam i
def physicalNull(lam:ℝ)(x:Trans→ℝ):M32:=spinCartan lam x ⟨0,1,0⟩
lemma true_timeConn(lam:ℝ)(x:Trans→ℝ):physicalTime lam x=timeConn lam x:=by
 rw [physicalTime,actual_spinCartan,actual_FluxU]
 simp [timeConn,Gmat,add_comm]
lemma true_transConn(lam:ℝ)(x:Trans→ℝ)(i:Trans):physicalTrans lam x i=A lam i:=by
 rw [physicalTrans,actual_spinCartan,actual_FluxI]
 simp
lemma true_nullConn(lam:ℝ)(x:Trans→ℝ):physicalNull lam x=0:=by rw [physicalNull,actual_spinCartan];simp
theorem actual_time(lam:ℝ)(x:Trans→ℝ)(u v:ℝ)(ψ:V32)(q:S32):
 HasDerivAt (fun t=>(wave lam x t v ψ) q) (-(physicalTime lam x*ᵥ wave lam x u v ψ) q) u:=by
 unfold wave
 have E:=clock_along_jet lam u (Pmat lam x) ψ q
 rw [mul_neg,←time_transport,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,Pi.neg_apply] at E
 rw [true_timeConn]
 exact E
lemma affine_scalar(a b:ℂ):HasDerivAt (fun t:ℝ=>a-(t:ℂ) • b) (-b) 0:=by
 have E:HasDerivAt (fun t:ℝ=>(t:ℂ)) (1:ℂ) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp
 convert (E.mul_const b).const_sub a using 1 <;>simp [smul_eq_mul]
theorem actual_trans(lam:ℝ)(x:Trans→ℝ)(u v:ℝ)(ψ:V32)(i:Trans)(q:S32):
 HasDerivAt (fun t=>(wave lam (shiftAxis x i t) u v ψ) q)
 (-(physicalTrans lam x i*ᵥ wave lam x u v ψ) q) 0:=by
 unfold wave
 simp_rw [P_shift,Matrix.sub_mulVec,Matrix.smul_mulVec,Pi.sub_apply,Pi.smul_apply]
 rw [true_transConn,Matrix.mulVec_mulVec,transverse_read]
 exact affine_scalar ((Pmat lam x*ᵥ clock lam u ψ) q) ((A lam i*ᵥ clock lam u ψ) q)
theorem actual_passive(lam:ℝ)(x:Trans→ℝ)(u v:ℝ)(ψ:V32)(q:S32):
 HasDerivAt (fun t=>(wave lam x u t ψ) q) (-(physicalNull lam x*ᵥ wave lam x u v ψ) q) v:=by
 rw [true_nullConn,Matrix.zero_mulVec,Pi.zero_apply,neg_zero]
 exact hasDerivAt_const _ _
#print axioms wave_chiral
#print axioms actual_time
#print axioms actual_trans
#print axioms actual_passive
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
