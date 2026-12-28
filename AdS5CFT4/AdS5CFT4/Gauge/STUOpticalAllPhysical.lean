import AdS5CFT4.Gauge.STUOpticalAllHorizon
import AdS5CFT4.Gauge.OpticalOpenLinear
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology
def optEFda(Q:Charge)(h:ℝ)(s:ℂ)(v:OState)(u:ℝ)(i:Fin 3):ℂ:=
  (v.2 i+s*(α Q h u i:ℂ)*v.1 i)/(K Q h u i:ℂ)
theorem opt_ef_rows{Q:Charge}{h u:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈exterior)(s:ℂ)(v:OState)(i:Fin 3):
    (optEFOperator Q h s u v).1 i=optEFda Q h s v u i∧
    (optEFOperator Q h s u v).2 i=s*(α Q h u i:ℂ)*optEFda Q h s v u i+
      (mass Q h u:ℂ)*(sqrt (Q i):ℂ)*overlapC Q v.1:=by
  have A0:(α Q h u i:ℂ)≠0:=ofReal_ne_zero.mpr (optAlpha_pos hp qp hu.1 i).ne'
  have B0:(optB Q h u:ℂ)≠0:=ofReal_ne_zero.mpr (optB_pos hp qp temp ⟨hu.1.le,hu.2.le⟩).ne'
  have U0:((1-u:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (sub_pos.mpr hu.2).ne'
  have U1:(1:ℂ)-(u:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr hu.2).ne'
  unfold optEFOperator optEFda
  change (-(1-u)⁻¹:ℝ) • (opticalApply Q (optHorCoeff Q h s u) v).1 i=_∧
    (-(1-u)⁻¹:ℝ) • (opticalApply Q (optHorCoeff Q h s u) v).2 i=_
  have BB:black Q h u=(1-u)*optB Q h u:=rfl
  simp [optHorCoeff,opticalApply,K,BB]
  constructor <;> norm_num [Complex.real_smul] <;>push_cast <;>field_simp [A0,B0,U0,U1] <;>ring
theorem opt_momentum_read{Q:Charge}{h u:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈exterior)(s:ℂ)(v:OState)(i:Fin 3):
    (K Q h u i:ℂ)*optEFda Q h s v u i-s*(α Q h u i:ℂ)*v.1 i=v.2 i:=by
  unfold optEFda
  field_simp [ofReal_ne_zero.mpr (physical_positive hp qp temp hu i).1.ne'] <;>ring
theorem opt_state_fst_jet{y:ℝ→OState}{u:ℝ}{v:OState}(J:HasDerivAt y v u)(i:Fin 3):HasDerivAt (fun t=>(y t).1 i) (v.1 i) u:=by
  have F:HasDerivAt (fun t=>(y t).1) v.1 u:=(ContinuousLinearMap.fst ℝ CVec CVec).hasFDerivAt.comp_hasDerivAt u J
  exact hasDerivAt_pi.mp F i
theorem opt_state_snd_jet{y:ℝ→OState}{u:ℝ}{v:OState}(J:HasDerivAt y v u)(i:Fin 3):HasDerivAt (fun t=>(y t).2 i) (v.2 i) u:=by
  have F:HasDerivAt (fun t=>(y t).2) v.2 u:=(ContinuousLinearMap.snd ℝ CVec CVec).hasFDerivAt.comp_hasDerivAt u J
  exact hasDerivAt_pi.mp F i
def actual_optical_EFMode{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(y:ℝ→OState)
    (J:∀u∈exterior,HasDerivAt y (optEFOperator Q h s u (y u)) u):EFMode Q h s where
  a:=fun u=>(y u).1
  da:=fun u=>optEFda Q h s (y u) u
  aj:=fun u hu i=>(opt_state_fst_jet (J u hu) i).congr_deriv (opt_ef_rows hp qp temp hu s (y u) i).1
  pj:=by
    intro u hu i
    have T:=(opt_state_snd_jet (J u hu) i).congr_deriv (opt_ef_rows hp qp temp hu s (y u) i).2
    apply T.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    exact opt_momentum_read hp qp temp ht s (y t) i
#print axioms opt_ef_rows
#print axioms actual_optical_EFMode
end AdS5CFT4.Gauge.STUOpticalAll
