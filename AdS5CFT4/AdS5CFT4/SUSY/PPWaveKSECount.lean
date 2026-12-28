import AdS5CFT4.SUSY.PPWaveKSEPhysical
/-! Actual independent 32 real pp-wave KSE initial data.
IIB uses one complexified positive-chiral spinor, equivalent
to the genuine two real Majorana-Weyl spinors. The explicitly
constructed solutions read arbitrary such initial data. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix Dyon
def complexSeed:V16→ₗ[ℝ]V32 where
 toFun:=left
 map_add':=left_add
 map_smul':=by intro a v;ext p;cases p <;>simp [left]
lemma seed_chiral(v:V16):chirality*ᵥ complexSeed v=complexSeed v:=by
 change chirality*ᵥ left v=left v
 ext p
 cases p <;>simp [chirality,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,left]
def physicalWave(lam:ℝ)(x:Trans→ℝ)(u v:ℝ)(seed:V16):V32:=wave lam x u v (complexSeed seed)
theorem actual_physical_chiral(lam:ℝ)(x:Trans→ℝ)(u v:ℝ)(seed:V16):
 chirality*ᵥ physicalWave lam x u v seed=physicalWave lam x u v seed:=
 wave_chiral _ _ _ _ _ (seed_chiral seed)
lemma complexSeed_inj:Function.Injective complexSeed:=by intro u v h;exact left_inj_real h
theorem all_initial(lam:ℝ)(seed:V16):physicalWave lam 0 0 0 seed=complexSeed seed:=wave_origin _ _
theorem distinct_actual_waves(lam:ℝ)(s t:V16)
 (E:∀x u v,physicalWave lam x u v s=physicalWave lam x u v t):s=t:=by
 have H:=E 0 0 0
 rw [all_initial,all_initial] at H
 exact complexSeed_inj H
theorem thirtytwo_real_initial:Module.finrank ℝ (LinearMap.range complexSeed)=32:=by
 rw [←(LinearEquiv.ofInjective complexSeed complexSeed_inj).finrank_eq,real_initial_dim]
def actual_two_MW_parameters: V16≃ₗ[ℝ](MWfixed×MWfixed):=MajoranaWeylDecomp
#print axioms actual_physical_chiral
#print axioms distinct_actual_waves
#print axioms thirtytwo_real_initial
#print axioms actual_two_MW_parameters
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
