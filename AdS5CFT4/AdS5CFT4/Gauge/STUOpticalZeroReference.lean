import AdS5CFT4.Gauge.STUOpticalZeroUnique
import AdS5CFT4.Gauge.STUOpticalMatrixFamily
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology
set_option maxHeartbeats 400000

theorem optEFda_from_momentum{Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){u:ℝ}(hu:u∈exterior)(i:Fin 3):
    optEFda Q h s (m.a u,efMomentum Q h s m.a m.da u) u i=m.da u i:=by
  unfold optEFda efMomentum
  field_simp [ofReal_ne_zero.mpr (physical_positive hp qp temp hu i).1.ne'] <;>ring

def ingoingOfContinuousEF{Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(A:∀i,Continuous (fun u=>m.a u i))(D:∀i,Continuous (fun u=>m.da u i)):Ingoing Q h s (m.a 1) where
  state:=fun u=>(m.a u,efMomentum Q h s m.a m.da u)
  evolution:=by
    intro u hu
    have J:=hasDerivAt_pi.mpr (m.aj u hu)
    have P:=hasDerivAt_pi.mpr (m.pj u hu)
    apply (J.prodMk P).congr_deriv
    apply Prod.ext <;>funext i
    · have E:=optEFda_from_momentum m hp qp temp hu i
      have F:=(opt_ef_rows hp qp temp hu s (m.a u,efMomentum Q h s m.a m.da u) i).1
      exact E.symm.trans F.symm
    · have E:=optEFda_from_momentum m hp qp temp hu i
      have F:=(opt_ef_rows hp qp temp hu s (m.a u,efMomentum Q h s m.a m.da u) i).2
      rw [E] at F
      exact F.symm
  horizon:=by
    let H:HorizonData m:=⟨m.a 1,m.da 1,fun i=>(A i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,fun i=>(D i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    exact (tendsto_pi_nhds.mpr H.aJet).prodMk_nhds (tendsto_pi_nhds.mpr (IR_momentum H qp))

def zeroOldMode(P:STUOptical.Params)(j:CVec):EFMode P.Q P.h 0:=STUOptical.actualMode P (STUOptical.Volterra.good0 (STUOptical.input P)) j
def zeroOldIngoing(P:STUOptical.Params)(j:CVec):Ingoing P.Q P.h 0 ((zeroOldMode P j).a 1):=
  ingoingOfContinuousEF (zeroOldMode P j) P.hp P.qp P.temp (STUOptical.rawA_cont P 0 (STUOptical.seed P 0 j))
    (STUOptical.rawD_cont P 0 (STUOptical.seed P 0 j))
#print axioms ingoingOfContinuousEF
#print axioms zeroOldIngoing
end AdS5CFT4.Gauge.STUOpticalAll
