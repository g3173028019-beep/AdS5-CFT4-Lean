import AdS5CFT4.Gauge.STUOpticalAllIngoing
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology BigOperators ComplexConjugate

def optConjV(c:CVec):CVec:=fun i=>conj (c i)
def optConjState(v:OState):OState:=(optConjV v.1,optConjV v.2)
theorem opt_conj_cont:Continuous optConjState:=by
  have H:Continuous optConjV:=continuous_pi fun i=>Complex.continuous_conj.comp (continuous_apply i)
  exact (H.comp continuous_fst).prodMk (H.comp continuous_snd)
theorem opt_conj_overlap(Q:Charge)(v:CVec):conj (overlapC Q v)=overlapC Q (optConjV v):=by
  unfold overlapC optConjV
  simp only [map_sum,map_mul,Complex.conj_ofReal]
theorem opt_conj_da(Q:Charge)(h:ℝ)(s:ℂ)(u:ℝ)(v:OState)(i:Fin 3):conj (optEFda Q h s v u i)=optEFda Q h (conj s) (optConjState v) u i:=by
  simp [optEFda,optConjState,optConjV]
theorem opt_conj_rhs{Q:Charge}{h u:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈exterior)(s:ℂ)(v:OState):
    optConjState (optEFOperator Q h s u v)=optEFOperator Q h (conj s) u (optConjState v):=by
  apply Prod.ext <;>funext i
  · change conj ((optEFOperator Q h s u v).1 i)=_
    rw [(opt_ef_rows hp qp temp hu s v i).1,(opt_ef_rows hp qp temp hu (conj s) (optConjState v) i).1,opt_conj_da]
  · change conj ((optEFOperator Q h s u v).2 i)=_
    rw [(opt_ef_rows hp qp temp hu s v i).2,(opt_ef_rows hp qp temp hu (conj s) (optConjState v) i).2]
    simp only [map_add,map_mul,Complex.conj_ofReal,opt_conj_da,opt_conj_overlap] <;>rfl

def optConjIngoing{Q:Charge}{h:ℝ}{s:ℂ}{c:CVec}(U:Ingoing Q h s c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):Ingoing Q h (conj s) (optConjV c) where
  state:=fun u=>optConjState (U.state u)
  evolution:=by
    intro u hu
    let v:=optEFOperator Q h s u (U.state u)
    have A:HasDerivAt (fun t=>optConjV (U.state t).1) (optConjV v.1) u:=by
      apply hasDerivAt_pi.mpr
      intro i
      exact conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u (opt_state_fst_jet (U.evolution u hu) i)
    have B:HasDerivAt (fun t=>optConjV (U.state t).2) (optConjV v.2) u:=by
      apply hasDerivAt_pi.mpr
      intro i
      exact conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u (opt_state_snd_jet (U.evolution u hu) i)
    exact (A.prodMk B).congr_deriv (opt_conj_rhs hp qp temp hu s (U.state u))
  horizon:=by
    have C:=opt_conj_cont.continuousAt.tendsto.comp U.horizon
    have E:optConjState (optHorSeed Q h s c)=optHorSeed Q h (conj s) (optConjV c):=by
      apply Prod.ext
      · rfl
      · funext i
        simp [optConjState,optConjV,optHorSeed]
    rw [E] at C
    exact C
#print axioms opt_conj_rhs
#print axioms optConjIngoing
end AdS5CFT4.Gauge.STUOpticalAll
