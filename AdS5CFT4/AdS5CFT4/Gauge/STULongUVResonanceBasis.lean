import AdS5CFT4.Gauge.STULongUVSourceLimit
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
def uvMask(z:State15):State15:=fun i=>if i=4 then 0 else z i
def uvMaskL:State15→ₗ[ℂ]State15 where
  toFun:=uvMask
  map_add' a b:=by funext i;by_cases H:i=4 <;>simp [uvMask,H,Pi.add_apply]
  map_smul' c a:=by funext i;by_cases H:i=4 <;>simp [uvMask,H,Pi.smul_apply]
def uvMaskC:State15→L[ℂ]State15:=uvMaskL.toContinuousLinearMap
def uvLogNil(s p:ℂ)(src:UVSources):State15:=
  ![0,0,0,(s^2*src 2-p^2*src 0-2*s*p*src 1)/12,0,src 3,0,src 4,0,src 5,0,src 6,0,src 7,0]
theorem uv_log_nil_lin(s p aa bb:ℂ)(a b:UVSources):
    uvLogNil s p (aa • a+bb • b)=aa • uvLogNil s p a+bb • uvLogNil s p b:=by
  funext i;fin_cases i <;>norm_num [uvLogNil,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring
def uvLogNilL(s p:ℂ):UVSources→ₗ[ℂ]State15 where
  toFun:=uvLogNil s p
  map_add' a b:=by simpa using uv_log_nil_lin s p 1 1 a b
  map_smul' c a:=by simpa [uvLogNil,Pi.zero_apply] using uv_log_nil_lin s p c 0 a 0
def uvLogNilC(s p:ℂ):UVSources→L[ℂ]State15:=(uvLogNilL s p).toContinuousLinearMap
theorem uv_nil_log_source(s p:ℂ)(a:State15):
    uvNil s p (uvBasisC s p 1 a)=uvLogNilC s p (uvSourceRead a):=by
  change uvNil s p (uvBasis s p 1 a)=uvLogNil s p (uvSourceRead a)
  funext i;fin_cases i <;>norm_num [uvNil,uvBasis,uvLogNil,uvSourceRead,soundSource] <;>ring
theorem uv_mask_residue(s p:ℂ)(z:State15):uvMaskC (uvDiag z+uvNil s p z)=uvNil s p z:=by
  change uvMask (uvDiag z+uvNil s p z)=uvNil s p z
  funext i;fin_cases i <;>norm_num [uvMask,uvDiag,uvNil,Pi.add_apply]
theorem uv_mask_missing_bound(z:State15):‖z-uvMaskC z‖≤‖z 4‖:=by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖z i-uvMask z i‖≤‖z 4‖
  by_cases H:i=4
  · simp [uvMask,H]
  · simp [uvMask,H]
#print axioms uv_nil_log_source
#print axioms uv_mask_residue
#print axioms uv_mask_missing_bound
end AdS5CFT4.Gauge.STULongDual
