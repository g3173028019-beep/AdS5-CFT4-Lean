import AdS5CFT4.Gauge.STUOpticalRealStateUnique
import AdS5CFT4.Gauge.STUOpticalDCGlobal
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology

theorem opt_real_zero_seed_full{Q:Charge}{h ω:ℝ}{c:CVec}(U:Ingoing Q h (STUOptical.freq ω) c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(wn:ω≠0)(Z:c=0):∀u∈exterior,U.state u=0:=by
  subst c
  exact opt_real_zero_horizon_state U hp qp temp wn

theorem actual_real_same_source_full{Q:Charge}{h ω:ℝ}{c d:CVec}(U:Ingoing Q h (STUOptical.freq ω) c)(V:Ingoing Q h (STUOptical.freq ω) d)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(wn:ω≠0)
    (D:OpticalUVData (allCanonical U hp qp temp))(E:OpticalUVData (allCanonical V hp qp temp))(S:D.src=E.src):EqOn U.state V.state exterior:=by
  have H:=actual_real_same_source_seed U V hp qp temp wn D E S
  intro u hu
  exact sub_eq_zero.mp (opt_real_zero_seed_full (optDifference U V) hp qp temp wn (sub_eq_zero.mpr H) u hu)

theorem actual_real_response_unique{Q:Charge}{h ω:ℝ}{c d:CVec}(U:Ingoing Q h (STUOptical.freq ω) c)(V:Ingoing Q h (STUOptical.freq ω) d)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(wn:ω≠0)
    (D:OpticalUVData (allCanonical U hp qp temp))(E:OpticalUVData (allCanonical V hp qp temp))(S:D.src=E.src):D.resp=E.resp:=by
  have F:=actual_real_same_source_full U V hp qp temp wn D E S
  funext i
  apply tendsto_nhds_unique_of_eventuallyEq (D.momentumLimit i) (E.momentumLimit i)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u hu
  let s:=STUOptical.freq ω
  have J {a:CVec}(W:Ingoing Q h s a):(allCanonical W hp qp temp).J u i=multiplier Q h s u*(W.state u).2 i:=by
    change multiplier Q h s u*efMomentum Q h s (ingoingEF W hp qp temp).a (ingoingEF W hp qp temp).da u i=_
    exact congrArg (fun z:ℂ=>multiplier Q h s u*z) (opt_momentum_read hp qp temp hu s (W.state u) i)
  rw [J U,J V,F hu,S]

theorem actual_real_bvp_complete(P:STUOptical.Params){ω:ℝ}(wn:ω≠0)(j:CVec):
    ∃c:CVec,∃U:Ingoing P.Q P.h (STUOptical.freq ω) c,∃D:OpticalUVData (allCanonical U P.hp P.qp P.temp),
      D.src=j∧D.resp=realOpticalResponse P ω j∧
        ∀{d:CVec}(V:Ingoing P.Q P.h (STUOptical.freq ω) d)(E:OpticalUVData (allCanonical V P.hp P.qp P.temp)),E.src=j→
          EqOn U.state V.state exterior∧E.resp=realOpticalResponse P ω j:=by
  obtain ⟨c,U,D,S,T,N⟩:=(actual_real_optical_read P wn).2 j
  refine ⟨c,U,D,S,T,?_⟩
  intro d V E H
  have F:=actual_real_same_source_full U V P.hp P.qp P.temp wn D E (S.trans H.symm)
  exact ⟨F,(actual_real_response_unique U V P.hp P.qp P.temp wn D E (S.trans H.symm)).symm.trans T⟩
#print axioms actual_real_same_source_full
#print axioms actual_real_bvp_complete
end AdS5CFT4.Gauge.STUOpticalAll
