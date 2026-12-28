import AdS5CFT4.Gauge.STULongFuchsAnalytic
import AdS5CFT4.Gauge.STULongComplexFrequency
import Mathlib.Analysis.Normed.Operator.Bilinear
/-! Literal analytic operator of the original Fuchs system.
The column operator is constructed from actual physical
coefficients and independently identified with the original
constraint/matter operator on the exterior and by continuity
at the horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset Filter Set AdS5CFT4.Moduli.STU
open scoped BigOperators Topology
theorem physical_fuchs_exterior{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:State15)(i:Fin 15):
    let x:ℂ:=(r-h:ℝ)
    physicalFuchs Q h s (k:ℂ) r a i=
      x^(1-weight i)*physSlope Q h qp s (k:ℂ) (r,horToStatic x a) i-(horNu Q h s+(weight i:ℂ))*a i:=by
  dsimp only
  have ap:=physical_ap hp hr qp temp
  have pn:=physical_complex_det hp hr qp temp s k hk hs.ne'
  have xn:((r-h:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (sub_pos.mpr hr).ne'
  unfold physicalFuchs
  rw [←actual_hor_bg hp hr qp temp]
  rw [hor_true_rhs _ _ _ _ _ _ _ _ _ xn pn]
  unfold physSlope stateSlope
  rw [actual_safe_base Q _ r qp (hp.trans hr) ap]
theorem hor_static_linear(x:ℂ)(hx:x≠0)(aa bb:ℂ)(a b:State15):
    horToStatic x (linState aa bb a b)=linState aa bb (horToStatic x a) (horToStatic x b):=by
  funext i
  simp only [hor_state_read _ hx,linState]
  ring
theorem physical_fuchs_linear_ext{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(aa bb:ℂ)(a b:State15):
    physicalFuchs Q h s (k:ℂ) r (linState aa bb a b)=
      linState aa bb (physicalFuchs Q h s (k:ℂ) r a) (physicalFuchs Q h s (k:ℂ) r b):=by
  let x:ℂ:=(r-h:ℝ)
  have xn:x≠0:=ofReal_ne_zero.mpr (sub_pos.mpr hr).ne'
  funext i
  change physicalFuchs Q h s (k:ℂ) r (linState aa bb a b) i=
    aa*physicalFuchs Q h s (k:ℂ) r a i+bb*physicalFuchs Q h s (k:ℂ) r b i
  simp only [physical_fuchs_exterior hp hr qp temp hs hk]
  rw [hor_static_linear ((r-h:ℝ):ℂ) xn]
  simp only [←physLin_apply]
  rw [show linState aa bb (horToStatic x a) (horToStatic x b)=
    aa • horToStatic x a+bb • horToStatic x b by rfl]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,linState]
  ring
def fuchsLinExt{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0):State15→ₗ[ℂ]State15 where
  toFun:=physicalFuchs Q h s (k:ℂ) r
  map_add' a b:=by simpa only [combo_add] using physical_fuchs_linear_ext hp hr qp temp hs hk 1 1 a b
  map_smul' c a:=by simpa only [combo_smul,RingHom.id_apply] using physical_fuchs_linear_ext hp hr qp temp hs hk c 0 a 0
def fuchsRankOne(j:Fin 15):State15→L[ℂ](State15→L[ℂ]State15):=
  StrongDual.smulRightL ℂ State15 State15 (ContinuousLinearMap.proj j)
def fuchsOperator(Q:Charge)(h:ℝ)(s k:ℂ)(r:ℝ):State15→L[ℂ]State15:=
  ∑j:Fin 15,fuchsRankOne j (physicalFuchs Q h s k r (stdVec j))
theorem fuchs_operator_sum(Q:Charge)(h:ℝ)(s k:ℂ)(r:ℝ)(a:State15):
    fuchsOperator Q h s k r a=∑j:Fin 15,a j • physicalFuchs Q h s k r (stdVec j):=by
  unfold fuchsOperator
  change (ContinuousLinearMap.apply ℂ State15 a) (∑j:Fin 15,fuchsRankOne j (physicalFuchs Q h s k r (stdVec j)))=_
  rw [map_sum]
  simp [fuchsRankOne]
theorem actual_fuchs_operator_ext{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:State15):
    fuchsOperator Q h s (k:ℂ) r a=physicalFuchs Q h s (k:ℂ) r a:=by
  let A:=fuchsLinExt hp hr qp temp hs hk
  have H:=congrArg A (unit_vec_sum a)
  rw [map_sum] at H
  simp only [map_smul] at H
  rw [fuchs_operator_sum]
  exact H
theorem fuchs_operator_analytic{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0):
    AnalyticAt ℝ (fuchsOperator Q h s (k:ℂ)) h:=by
  unfold fuchsOperator
  apply Finset.analyticAt_fun_sum
  intro j hj
  exact ((fuchsRankOne j).restrictScalars ℝ).analyticAt _ |>.comp (physical_fuchs_analytic hp qp temp hs hk (stdVec j))
theorem actual_fuchs_operator_horizon{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:State15):
    fuchsOperator Q h s (k:ℂ) h a=physicalFuchs Q h s (k:ℂ) h a:=by
  have A:ContinuousAt (fuchsOperator Q h s (k:ℂ)) h:=(fuchs_operator_analytic hp qp temp hs hk).continuousAt
  have C:ContinuousAt (fun r=>fuchsOperator Q h s (k:ℂ) r a) h:=A.clm_apply continuousAt_const
  have B:ContinuousAt (fun r=>physicalFuchs Q h s (k:ℂ) r a) h:=(physical_fuchs_analytic hp qp temp hs hk a).continuousAt
  have EQ:∀ᶠ r in 𝓝[>] h,fuchsOperator Q h s (k:ℂ) r a=physicalFuchs Q h s (k:ℂ) r a:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact actual_fuchs_operator_ext hp hr qp temp hs hk a
  exact tendsto_nhds_unique_of_eventuallyEq C.continuousWithinAt B.continuousWithinAt EQ
#print axioms physical_fuchs_exterior
#print axioms fuchs_operator_analytic
#print axioms actual_fuchs_operator_horizon
end AdS5CFT4.Gauge.STULongDual
