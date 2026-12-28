import AdS5CFT4.Gauge.STUOpticalZeroReference
import AdS5CFT4.Gauge.STUOpticalMatrixDC
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology BigOperators ComplexConjugate
set_option maxHeartbeats 400000

theorem actual_real_same_source_seed{Q:Charge}{h ω:ℝ}{c d:CVec}(U:Ingoing Q h (STUOptical.freq ω) c)(V:Ingoing Q h (STUOptical.freq ω) d)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(wn:ω≠0)
    (D:OpticalUVData (allCanonical U hp qp temp))(E:OpticalUVData (allCanonical V hp qp temp))(S:D.src=E.src):c=d:=by
  let W:=optDifference U V
  let m:=ingoingEF W hp qp temp
  obtain ⟨F⟩:=actual_optical_uv_data (canonical m hp qp temp) hp qp temp
  have H:F.src=0:=by
    funext i
    have A:=optical_actual_ef_source (ingoingEF U hp qp temp) hp qp temp D i
    have B:=optical_actual_ef_source (ingoingEF V hp qp temp) hp qp temp E i
    have C:Tendsto (fun u=>m.a u i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      change Tendsto (fun u=>(U.state u).1 i-(V.state u).1 i) _ _
      have T:=A.sub B
      rw [S,sub_self] at T
      exact T
    exact tendsto_nhds_unique (optical_actual_ef_source m hp qp temp F i) C
  exact sub_eq_zero.mp (opt_real_sourcefree_seed_zero W hp qp temp wn F H)

theorem actual_same_family_dc_value(P:STUOptical.Params){G ω:ℝ}(gp:0<G)(wn:ω≠0)
    (hs:STUOptical.Volterra.good (STUOptical.input P) (STUOptical.freq ω))
    (H:IsUnit (STUOptical.Volterra.source (STUOptical.input P) (STUOptical.freq ω)))
    (a:STUOptical.Vec){c:CVec}(U:Ingoing P.Q P.h (STUOptical.freq ω) c)
    (D:OpticalUVData (allCanonical U P.hp P.qp P.temp))(S:D.src=STUOptical.complexSource a):
    -(∑i:Fin 3,conj (D.src i)*D.resp i).im/(16*Real.pi*G*ω)=STUOptical.dcRead P G a ω:=by
  let j:=STUOptical.complexSource a
  let s:=STUOptical.freq ω
  let m:=STUOptical.actualMode P hs j
  let V:=ingoingOfContinuousEF m P.hp P.qp P.temp
    (STUOptical.rawA_cont P s (STUOptical.seed P s j)) (STUOptical.rawD_cont P s (STUOptical.seed P s j))
  obtain ⟨E⟩:=actual_optical_uv_data (allCanonical V P.hp P.qp P.temp) P.hp P.qp P.temp
  have A:E.src=j:=by
    funext i
    have T:=((STUOptical.rawA_cont P s (STUOptical.seed P s j) i).continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rw [STUOptical.actual_source P H j i] at T
    exact tendsto_nhds_unique (optical_actual_ef_source (ingoingEF V P.hp P.qp P.temp) P.hp P.qp P.temp E i) T
  have C:c=m.a 1:=actual_real_same_source_seed U V P.hp P.qp P.temp wn D E (S.trans A.symm)
  rw [(actual_real_absorption U P.hp P.qp P.temp wn gp D).1,C]
  unfold optHorizonAbs STUOptical.dcRead
  have α0(i:Fin 3):α P.Q P.h 1 i/(16*Real.pi*G)=STUIncoherent.sigmaH P.Q G P.h i:=by
    have E:=STURCurrentMode.actual_alpha P.hp (y:=1) zero_lt_one P.qp i
    rw [div_one] at E
    rw [←E,STUIncoherent.actual_alpha_normalization gp P.hp P.qp]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [←α0,show m.a 1 i=STUOptical.profile P s j i VectorShear.one from (STUOptical.value_profile P s j VectorShear.one i).symm]
  unfold s j
  simp only [Complex.normSq_apply,pow_two]
  ring
#print axioms actual_real_same_source_seed
#print axioms actual_same_family_dc_value
end AdS5CFT4.Gauge.STUOpticalAll
