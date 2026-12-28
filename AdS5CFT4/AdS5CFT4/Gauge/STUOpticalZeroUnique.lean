import AdS5CFT4.Gauge.STUOpticalRealMeasured
import AdS5CFT4.Gauge.STURCurrentModeStatic
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology BigOperators ComplexConjugate
set_option maxHeartbeats 400000

theorem opt_static_sourcefree_state{Q:Charge}{h:ℝ}{c:CVec}(U:Ingoing Q h 0 c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(D:OpticalUVData (allCanonical U hp qp temp))(S:D.src=0):
    ∀u∈exterior,U.state u=0:=by
  let m:=allCanonical U hp qp temp
  have UV:Tendsto (staticWork m) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    change Tendsto (fun u=>(workC m u).re) _ _
    simpa only [staticWork,Function.comp_def,Complex.zero_re] using Complex.continuous_re.continuousAt.tendsto.comp (optical_uv_sourcefree_work D S)
  have A (i:Fin 3):Tendsto (fun u=>m.U u i) (𝓝[<] (1:ℝ)) (𝓝 (c i)):=by
    change Tendsto (fun u=>multiplier Q h 0 u*(ingoingEF U hp qp temp).a u i) _ _
    simpa only [multiplier,neg_zero,zero_mul,Complex.exp_zero,one_mul] using ingoing_horizon_a U hp qp temp i
  have B (i:Fin 3):Tendsto (fun u=>m.J u i) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    change Tendsto (fun u=>multiplier Q h 0 u*efMomentum Q h 0 (ingoingEF U hp qp temp).a (ingoingEF U hp qp temp).da u i) _ _
    simpa only [multiplier,neg_zero,zero_mul,Complex.exp_zero,one_mul] using ingoing_horizon_momentum U hp qp temp i
  have H (i:Fin 3):Tendsto (fun u=>conj (m.U u i)*m.J u i) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    simpa only [mul_zero,Function.comp_apply] using (Complex.continuous_conj.continuousAt.tendsto.comp (A i)).mul (B i)
  have C:Tendsto (workC m) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have E:=((H 0).add (H 1)).add (H 2)
    simp only [add_zero] at E
    apply E.congr;intro u;unfold workC;norm_num [Fin.sum_univ_three]
  have IR:Tendsto (staticWork m) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    change Tendsto (fun u=>(workC m u).re) _ _
    simpa only [staticWork,Function.comp_def,Complex.zero_re] using Complex.continuous_re.continuousAt.tendsto.comp C
  have F (i:Fin 3):Tendsto (fun u=>m.U u i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have T:=D.sourceLimit i;rw [S] at T;exact T
  have J:=static_no_momentum m hp qp temp UV IR
  have Z:=static_no_field m hp qp temp UV IR F
  intro u hu
  apply Prod.ext
  · funext i
    have E:multiplier Q h 0 u*(U.state u).1 i=0:=Z u hu i
    exact (mul_eq_zero.mp E).resolve_left (multiplier_nonzero Q h 0 u)
  · funext i
    have E:multiplier Q h 0 u*efMomentum Q h 0 (ingoingEF U hp qp temp).a (ingoingEF U hp qp temp).da u i=0:=J u hu i
    exact (opt_momentum_read hp qp temp hu 0 (U.state u) i).symm.trans ((mul_eq_zero.mp E).resolve_left (multiplier_nonzero Q h 0 u))

theorem opt_static_sourcefree_seed_zero{Q:Charge}{h:ℝ}{c:CVec}(U:Ingoing Q h 0 c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(D:OpticalUVData (allCanonical U hp qp temp))(S:D.src=0):c=0:=by
  have Z:=opt_static_sourcefree_state U hp qp temp D S
  funext i
  apply tendsto_nhds_unique_of_eventuallyEq (ingoing_horizon_a U hp qp temp i) tendsto_const_nhds
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u hu
  exact congrArg (fun v:OState=>v.1 i) (Z u hu)

theorem actual_optical_static_same_source{Q:Charge}{h:ℝ}{c d:CVec}(U:Ingoing Q h 0 c)(V:Ingoing Q h 0 d)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (D:OpticalUVData (allCanonical U hp qp temp))(E:OpticalUVData (allCanonical V hp qp temp))(S:D.src=E.src):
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
  exact sub_eq_zero.mp (opt_static_sourcefree_state W hp qp temp F H u hu)
theorem actual_optical_static_response_unique{Q:Charge}{h:ℝ}{c d:CVec}(U:Ingoing Q h 0 c)(V:Ingoing Q h 0 d)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (D:OpticalUVData (allCanonical U hp qp temp))(E:OpticalUVData (allCanonical V hp qp temp))(S:D.src=E.src):D.resp=E.resp:=by
  have F:=actual_optical_static_same_source U V hp qp temp D E S
  funext i
  apply tendsto_nhds_unique_of_eventuallyEq (D.momentumLimit i) (E.momentumLimit i)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u hu
  have J {a:CVec}(W:Ingoing Q h 0 a):(allCanonical W hp qp temp).J u i=multiplier Q h 0 u*(W.state u).2 i:=by
    change multiplier Q h 0 u*efMomentum Q h 0 (ingoingEF W hp qp temp).a (ingoingEF W hp qp temp).da u i=_
    exact congrArg (fun z:ℂ=>multiplier Q h 0 u*z) (opt_momentum_read hp qp temp hu 0 (W.state u) i)
  rw [J U,J V,F hu,S]
#print axioms opt_static_sourcefree_state
#print axioms actual_optical_static_response_unique
end AdS5CFT4.Gauge.STUOpticalAll
