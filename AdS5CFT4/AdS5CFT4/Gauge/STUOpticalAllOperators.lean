import AdS5CFT4.Gauge.STUOpticalAllBackground
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology
def optHorCoeff(Q:Charge)(h:ℝ)(s:ℂ)(u:ℝ):OCoeff:=
  (![fun _=> -s/(optB Q h u:ℂ),fun i=> -1/((optB Q h u:ℂ)*(α Q h u i:ℂ)),
     fun i=> -s^2*(α Q h u i:ℂ)/(optB Q h u:ℂ),fun _=> -s/(optB Q h u:ℂ)],
     ((-(1-u)*mass Q h u:ℝ):ℂ))
def optHorOp(Q:Charge)(h:ℝ)(s:ℂ)(x:ℝ):End OState:=opticalOp Q (optHorCoeff Q h s (1-x))
def optEFOperator(Q:Charge)(h:ℝ)(s:ℂ)(u:ℝ):End OState:=(-(1-u)⁻¹:ℝ) • opticalOp Q (optHorCoeff Q h s u)
def optUVCoeff(Q:Charge)(h:ℝ)(s:ℂ)(u:ℝ):OCoeff:=
  (![fun _=>0,fun i=>(u:ℂ)^2/((αbar Q h u i:ℂ)*(black Q h u:ℂ)),
     fun i=>s^2*(αbar Q h u i:ℂ)/(black Q h u:ℂ),fun _=>0],((u*mass Q h u:ℝ):ℂ))
def optUVOp(Q:Charge)(h:ℝ)(s:ℂ)(u:ℝ):End OState:=opticalOp Q (optUVCoeff Q h s u)
theorem opt_real_analytic_complex{f:ℝ→ℝ}{u:ℝ}(H:AnalyticAt ℝ f u):
    AnalyticAt ℝ (fun t=>(f t:ℂ)) u:=(Complex.ofRealCLM.analyticAt _).comp H
theorem opt_hor_coeff_analytic{Q:Charge}{h u:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈Ioc (0:ℝ) 1)(s:ℂ):
    AnalyticAt ℝ (optHorCoeff Q h s) u:=by
  have B:=opt_real_analytic_complex (optB_analytic Q h u qp)
  have B0:(optB Q h u:ℂ)≠0:=ofReal_ne_zero.mpr (optB_pos hp qp temp ⟨hu.1.le,hu.2⟩).ne'
  have A(i:Fin 3):=opt_real_analytic_complex (opt_alpha_analytic Q h u qp hu.1.ne' i)
  have A0(i:Fin 3):(α Q h u i:ℂ)≠0:=ofReal_ne_zero.mpr (optAlpha_pos hp qp hu.1 i).ne'
  have BA(i:Fin 3):(optB Q h u:ℂ)*(α Q h u i:ℂ)≠0:=mul_ne_zero B0 (A0 i)
  have M:=opt_mass_analytic Q h u hp qp
  unfold optHorCoeff
  apply AnalyticAt.prod
  · apply analyticAt_pi_iff.mpr;intro j;apply analyticAt_pi_iff.mpr;intro i
    fin_cases j
    · change AnalyticAt ℝ (fun t=> -s/(optB Q h t:ℂ)) u;fun_prop (disch:=first | exact BA i | assumption)
    · change AnalyticAt ℝ (fun t=> -1/((optB Q h t:ℂ)*(α Q h t i:ℂ))) u;fun_prop (disch:=first | exact BA i | assumption)
    · change AnalyticAt ℝ (fun t=> -s^2*(α Q h t i:ℂ)/(optB Q h t:ℂ)) u;fun_prop (disch:=first | exact BA i | assumption)
    · change AnalyticAt ℝ (fun t=> -s/(optB Q h t:ℂ)) u;fun_prop (disch:=first | exact BA i | assumption)
  · apply opt_real_analytic_complex;fun_prop
theorem opt_horizon_analytic{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ):AnalyticAt ℝ (optHorOp Q h s) 0:=by
  have A:=optical_op_analytic Q (opt_hor_coeff_analytic hp qp temp (u:=1) (by norm_num) s)
  have C:AnalyticAt ℝ (fun x:ℝ=>1-x) 0:=by fun_prop
  change AnalyticAt ℝ ((fun u=>opticalOp Q (optHorCoeff Q h s u)) ∘ (fun x:ℝ=>1-x)) 0
  have A':AnalyticAt ℝ (fun u=>opticalOp Q (optHorCoeff Q h s u)) (1-(0:ℝ)):=by simpa using A
  exact A'.comp C
theorem opt_ef_cont{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ):ContinuousOn (optEFOperator Q h s) exterior:=by
  intro u hu
  have A:=optical_op_analytic Q (opt_hor_coeff_analytic hp qp temp ⟨hu.1,hu.2.le⟩ s)
  have U:1-u≠0:=sub_ne_zero.mpr hu.2.ne'
  have B:AnalyticAt ℝ (fun t:ℝ=> -(1-t)⁻¹) u:=by fun_prop (disch:=first | exact BA i | assumption)
  exact ((B.smul A).continuousAt).continuousWithinAt
theorem opt_uv_coeff_analytic{Q:Charge}{h u:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈Ico (0:ℝ) 1)(s:ℂ):
    AnalyticAt ℝ (optUVCoeff Q h s) u:=by
  have B:=opt_real_analytic_complex (opt_black_analytic Q h u qp)
  have B0:(black Q h u:ℂ)≠0:=ofReal_ne_zero.mpr (black_positive hp qp temp hu).ne'
  have A(i:Fin 3):=opt_real_analytic_complex (opt_alphaBar_analytic Q h u qp i)
  have A0(i:Fin 3):(αbar Q h u i:ℂ)≠0:=ofReal_ne_zero.mpr (optAlphaBar_pos hp qp (u:=u) i).ne'
  have BA(i:Fin 3):(αbar Q h u i:ℂ)*(black Q h u:ℂ)≠0:=mul_ne_zero (A0 i) B0
  have M:=opt_mass_analytic Q h u hp qp
  have C:AnalyticAt ℝ (fun t:ℝ=>(t:ℂ)) u:=opt_real_analytic_complex analyticAt_id
  unfold optUVCoeff
  apply AnalyticAt.prod
  · apply analyticAt_pi_iff.mpr;intro j;apply analyticAt_pi_iff.mpr;intro i
    fin_cases j
    · change AnalyticAt ℝ (fun _:ℝ=>(0:ℂ)) u;fun_prop
    · change AnalyticAt ℝ (fun t:ℝ=>(t:ℂ)^2/((αbar Q h t i:ℂ)*(black Q h t:ℂ))) u;fun_prop (disch:=first | exact BA i | assumption)
    · change AnalyticAt ℝ (fun t=>s^2*(αbar Q h t i:ℂ)/(black Q h t:ℂ)) u;fun_prop (disch:=first | exact BA i | assumption)
    · change AnalyticAt ℝ (fun _:ℝ=>(0:ℂ)) u;fun_prop
  · apply opt_real_analytic_complex;fun_prop
theorem opt_uv_analytic{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ):AnalyticAt ℝ (optUVOp Q h s) 0:=
  optical_op_analytic Q (opt_uv_coeff_analytic hp qp temp (u:=0) (by norm_num) s)
#print axioms opt_horizon_analytic
#print axioms opt_ef_cont
#print axioms opt_uv_analytic
end AdS5CFT4.Gauge.STUOpticalAll
