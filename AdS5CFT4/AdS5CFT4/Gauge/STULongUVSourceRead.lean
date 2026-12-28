import AdS5CFT4.Gauge.STULongUVOperator
/-! Actual eight leading Dirichlet reads before the two
boundary longitudinal diffeomorphisms are quotiented. Three
metric components, two BF logs, and three Maxwell curls.
The latter are minus the r∂r dual axion velocities. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
abbrev UVSources:=Fin 8→ℂ
abbrev UVResponses:=Fin 5→ℂ
def uvSourceRead(a:State15):UVSources:=
  ![a 0,a 1,a 2,-2*a 5-a 6,-2*a 7-a 8,-a 10,-a 12,-a 14]
def uvResponseRead(a:State15):UVResponses:=![a 5,a 7,a 9,a 11,a 13]
def uvSourceTail(a:UVSources):UVResponses:=fun i=>a (i.addNat 3)
theorem source_tail_norm(a:UVSources):‖uvSourceTail a‖≤‖a‖:=by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
  intro i
  exact norm_le_pi_norm a (i.addNat 3)
theorem uv_source_lin(aa bb:ℂ)(a b:State15):
    uvSourceRead (linState aa bb a b)=aa • uvSourceRead a+bb • uvSourceRead b:=by
  funext i
  fin_cases i <;>norm_num [uvSourceRead,linState,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring
theorem uv_response_lin(aa bb:ℂ)(a b:State15):
    uvResponseRead (linState aa bb a b)=aa • uvResponseRead a+bb • uvResponseRead b:=by
  funext i
  fin_cases i <;>norm_num [uvResponseRead,linState,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
def uvSourceL:State15→ₗ[ℂ]UVSources where
  toFun:=uvSourceRead
  map_add' a b:=by simpa only [combo_add,one_smul] using uv_source_lin 1 1 a b
  map_smul' c a:=by simpa [linState,Pi.zero_apply,uvSourceRead] using uv_source_lin c 0 a 0
def uvResponseL:State15→ₗ[ℂ]UVResponses where
  toFun:=uvResponseRead
  map_add' a b:=by simpa only [combo_add,one_smul] using uv_response_lin 1 1 a b
  map_smul' c a:=by simpa [linState,Pi.zero_apply,uvResponseRead] using uv_response_lin c 0 a 0
def uvSourceC:State15→L[ℂ]UVSources:=uvSourceL.toContinuousLinearMap
def uvResponseC:State15→L[ℂ]UVResponses:=uvResponseL.toContinuousLinearMap
def uvTailL:UVSources→ₗ[ℂ]UVResponses where
  toFun:=uvSourceTail
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def uvTailC:UVSources→L[ℂ]UVResponses:=uvTailL.toContinuousLinearMap
theorem uv_source_residue(s p:ℂ)(a:State15):uvSourceRead (uvLimitRHS s p a)=0:=by
  funext i
  fin_cases i <;>norm_num [uvSourceRead,uvLimitRHS] <;>ring
theorem uv_source_operator_zero(Q:Charge)(h:ℝ){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:State15):
    uvSourceC (uvRankOperator Q h s (k:ℂ) 0 a)=0:=by
  rw [actual_uv_operator_zero Q h hs hk]
  exact uv_source_residue s (Complex.I*(k:ℂ)) a
theorem uv_response_actual_derivative(J:HorCoeff)(A G t s k:ℂ)(a:State15):
    uvResponseRead (uvHatRHS J A G t s k a)=uvSourceTail (uvSourceRead a):=by
  funext i
  fin_cases i <;>rfl
#print axioms uv_source_operator_zero
#print axioms uv_response_actual_derivative
end AdS5CFT4.Gauge.STULongDual
