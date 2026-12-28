import AdS5CFT4.Gauge.STUOpticalAllCombo
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology
def optDifference{Q:Charge}{h:ℝ}{s:ℂ}{c d:CVec}(U:Ingoing Q h s c)(V:Ingoing Q h s d):Ingoing Q h s (c-d) where
  state:=fun t=>U.state t-V.state t
  evolution:=by
    intro t ht
    exact ((U.evolution t ht).sub (V.evolution t ht)).congr_deriv (map_sub (optEFOperator Q h s t) _ _).symm
  horizon:=by
    have E:optHorSeed Q h s c-optHorSeed Q h s d=optHorSeed Q h s (c-d):=by
      change optHorSeedL Q h s c-optHorSeedL Q h s d=optHorSeedL Q h s (c-d)
      exact (map_sub (optHorSeedL Q h s) c d).symm
    rw [←E]
    exact U.horizon.sub V.horizon
theorem opt_sourcefree_state{Q:Charge}{h:ℝ}{s:ℂ}{c:CVec}(U:Ingoing Q h s c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hs:0<s.re)
    (D:OpticalUVData (canonical (ingoingEF U hp qp temp) hp qp temp))(Z:D.src=0):
    ∀u∈exterior,U.state u=0:=by
  let m:=ingoingEF U hp qp temp
  let v:=canonical m hp qp temp
  have W:=no_growth_at_work v hp qp temp hs (optical_uv_sourcefree_work D Z) (ingoing_optical_work U hp qp temp hs)
  intro u hu
  apply Prod.ext
  · funext i
    have E:multiplier Q h s u*(U.state u).1 i=0:=(W u hu i).1
    exact (mul_eq_zero.mp E).resolve_left (multiplier_nonzero Q h s u)
  · funext i
    have E:multiplier Q h s u*efMomentum Q h s m.a m.da u i=0:=(W u hu i).2
    have J:efMomentum Q h s m.a m.da u i=0:=(mul_eq_zero.mp E).resolve_left (multiplier_nonzero Q h s u)
    exact (opt_momentum_read hp qp temp hu s (U.state u) i).symm.trans J
theorem actual_optical_same_source_unique{Q:Charge}{h:ℝ}{s:ℂ}{c d:CVec}(U:Ingoing Q h s c)(V:Ingoing Q h s d)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hs:0<s.re)
    (D:OpticalUVData (canonical (ingoingEF U hp qp temp) hp qp temp))
    (E:OpticalUVData (canonical (ingoingEF V hp qp temp) hp qp temp))(S:D.src=E.src):
    EqOn U.state V.state exterior:=by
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
  intro u hu
  exact sub_eq_zero.mp (opt_sourcefree_state W hp qp temp hs F H u hu)
#print axioms actual_optical_same_source_unique
end AdS5CFT4.Gauge.STUOpticalAll
