import AdS5CFT4.Gauge.STULongUVAnalyticSource
/-! The full physical UV Fuchs operator as an actual continuous
linear map. Agreement with the original equations on the
exterior and the true residue at t=0 is independently shown.
Consequently the entire operator has an analytic extension. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
theorem uv_hat_static_linear(t:ℂ)(tn:t≠0)(aa bb:ℂ)(a b:State15):
    uvHatToStatic t (linState aa bb a b)=linState aa bb (uvHatToStatic t a) (uvHatToStatic t b):=by
  funext i
  simp only [uv_hat_read _ tn,linState]
  ring
theorem actual_uv_linear_ext{Q:Charge}{h t:ℝ}(hp:0<h)(tp:0<t)(hr:h<1/t)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(aa bb:ℂ)(a b:State15):
    physicalUVRHS Q h s (k:ℂ) t (linState aa bb a b)=
      linState aa bb (physicalUVRHS Q h s (k:ℂ) t a) (physicalUVRHS Q h s (k:ℂ) t b):=by
  have H(d:State15)(i:Fin 15):physicalUVRHS Q h s (k:ℂ) t d i=
    -(t:ℂ)^(-uvHatWeight i-1)*physSlope Q h qp s (k:ℂ) (1/t,uvHatToStatic (t:ℂ) d) i-(uvHatWeight i:ℂ)*d i:=by
    simpa only [one_div,inv_inv] using physical_uv_rhs_actual hp hr qp temp hs hk d i
  funext i
  change physicalUVRHS Q h s (k:ℂ) t (linState aa bb a b) i=
    aa*physicalUVRHS Q h s (k:ℂ) t a i+bb*physicalUVRHS Q h s (k:ℂ) t b i
  rw [H,H,H,uv_hat_static_linear _ (ofReal_ne_zero.mpr tp.ne')]
  simp only [←physLin_apply]
  rw [show linState aa bb (uvHatToStatic (t:ℂ) a) (uvHatToStatic (t:ℂ) b)=
    aa • uvHatToStatic (t:ℂ) a+bb • uvHatToStatic (t:ℂ) b by rfl]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,linState]
  ring
theorem uv_limit_linear(s p aa bb:ℂ)(a b:State15):
    uvLimitRHS s p (linState aa bb a b)=linState aa bb (uvLimitRHS s p a) (uvLimitRHS s p b):=by
  funext i
  fin_cases i <;>norm_num [uvLimitRHS,soundSource,linState] <;>ring
def uvLinExt{Q:Charge}{h t:ℝ}(hp:0<h)(tp:0<t)(hr:h<1/t)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0):State15→ₗ[ℂ]State15 where
  toFun:=physicalUVRHS Q h s (k:ℂ) t
  map_add' a b:=by simpa only [combo_add] using actual_uv_linear_ext hp tp hr qp temp hs hk 1 1 a b
  map_smul' c a:=by simpa only [combo_smul,RingHom.id_apply] using actual_uv_linear_ext hp tp hr qp temp hs hk c 0 a 0
def uvResidueLin(s p:ℂ):State15→ₗ[ℂ]State15 where
  toFun:=uvLimitRHS s p
  map_add' a b:=by simpa only [combo_add] using uv_limit_linear s p 1 1 a b
  map_smul' c a:=by simpa only [combo_smul,RingHom.id_apply] using uv_limit_linear s p c 0 a 0
def uvRankOperator(Q:Charge)(h:ℝ)(s k:ℂ)(t:ℝ):State15→L[ℂ]State15:=
  ∑j:Fin 15,fuchsRankOne j (physicalUVRHS Q h s k t (stdVec j))
theorem uv_operator_sum(Q:Charge)(h:ℝ)(s k:ℂ)(t:ℝ)(a:State15):
    uvRankOperator Q h s k t a=∑j:Fin 15,a j • physicalUVRHS Q h s k t (stdVec j):=by
  unfold uvRankOperator
  change (ContinuousLinearMap.apply ℂ State15 a) (∑j:Fin 15,fuchsRankOne j (physicalUVRHS Q h s k t (stdVec j)))=_
  rw [map_sum]
  simp [fuchsRankOne]
theorem actual_uv_operator_ext{Q:Charge}{h t:ℝ}(hp:0<h)(tp:0<t)(hr:h<1/t)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:State15):
    uvRankOperator Q h s (k:ℂ) t a=physicalUVRHS Q h s (k:ℂ) t a:=by
  let A:=uvLinExt hp tp hr qp temp hs hk
  have H:=congrArg A (unit_vec_sum a)
  rw [map_sum] at H
  simp only [map_smul] at H
  rw [uv_operator_sum]
  exact H
theorem actual_uv_operator_zero(Q:Charge)(h:ℝ){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:State15):
    uvRankOperator Q h s (k:ℂ) 0 a=uvLimitRHS s (Complex.I*(k:ℂ)) a:=by
  let A:=uvResidueLin s (Complex.I*(k:ℂ))
  have H:=congrArg A (unit_vec_sum a)
  rw [map_sum] at H
  simp only [map_smul] at H
  rw [uv_operator_sum]
  simp_rw [physical_uv_rhs_zero Q h hs hk]
  exact H
theorem physical_uv_rhs_analytic(Q:Charge)(h:ℝ){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:State15):
    AnalyticAt ℝ (fun t=>physicalUVRHS Q h s (k:ℂ) t a) 0:=by
  have H:=physical_uv_analytic Q (horizonM Q h)
  have E:=uv_hats_analytic Q (horizonM Q h)
  exact uv_hat_rhs_analytic H (by simp [physical_uv_zero]) (by simp [physical_uv_zero])
    E.1 E.2 s (k:ℂ) (uv_zero_nonzero Q _ hs hk) a
theorem uv_operator_analytic(Q:Charge)(h:ℝ){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0):
    AnalyticAt ℝ (uvRankOperator Q h s (k:ℂ)) 0:=by
  unfold uvRankOperator
  apply Finset.analyticAt_fun_sum
  intro j hj
  exact ((fuchsRankOne j).restrictScalars ℝ).analyticAt _ |>.comp (physical_uv_rhs_analytic Q h hs hk (stdVec j))
#print axioms actual_uv_operator_ext
#print axioms actual_uv_operator_zero
#print axioms uv_operator_analytic
end AdS5CFT4.Gauge.STULongDual
