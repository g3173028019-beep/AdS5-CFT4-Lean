import AdS5CFT4.Gauge.STULongFuchsBackground
import Mathlib.Analysis.Analytic.Constructions
/-! All literal physical Fuchs coefficient functions are real
analytic at the actual nonextremal horizon. The only remaining
denominator is the regularized Cramer determinant; its real
frequency locus is excluded on the open complex half-plane. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
structure HorAnalytic(J:ℝ→HorCoeff)(h:ℝ):Prop where
  A:AnalyticAt ℝ (fun r=>(J r).A) h
  C:AnalyticAt ℝ (fun r=>(J r).C) h
  D:AnalyticAt ℝ (fun r=>(J r).D) h
  α:AnalyticAt ℝ (fun r=>(J r).α) h
  γ:AnalyticAt ℝ (fun r=>(J r).γ) h
  Bp:AnalyticAt ℝ (fun r=>(J r).Bp) h
  xp:∀i,AnalyticAt ℝ (fun r=>(J r).xp i) h
  q:∀i,AnalyticAt ℝ (fun r=>(J r).q i) h
  Y0:∀i,AnalyticAt ℝ (fun r=>(J r).Y0 i) h
  U0:∀i,AnalyticAt ℝ (fun r=>(J r).U0 i) h
  ell:AnalyticAt ℝ (fun r=>(J r).ell) h
  ellq:∀i,AnalyticAt ℝ (fun r=>(J r).ellq i) h
theorem real_analytic_complex{f:ℝ→ℝ}{h:ℝ}(H:AnalyticAt ℝ f h):
    AnalyticAt ℝ (fun r=>(f r:ℂ)) h:=
  (Complex.ofRealCLM.analyticAt _).comp H
theorem actual_hor_analytic{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):HorAnalytic (physicalHor Q h) h:=by
  have A0:=horizonA_pos hp qp temp
  have P0:=Ppos hp qp
  have B0(i:N):0<bPoly Q h i:=Bpos hp qp i
  have A:AnalyticAt ℝ (horizonA Q h) h:=by unfold horizonA;fun_prop
  have P:AnalyticAt ℝ (pPoly Q) h:=by unfold pPoly Moduli.STU.P Moduli.STU.B;fun_prop
  have B(i:N):AnalyticAt ℝ (fun r=>bPoly Q r i) h:=by unfold bPoly Moduli.STU.B;fun_prop
  have R:AnalyticAt ℝ (fun r:ℝ=>r) h:=analyticAt_id
  have w0(i:N):AnalyticAt ℝ (fun r=>w Q r i) h:=(B i).inv (B0 i).ne'
  have C:AnalyticAt ℝ (c Q) h:=((w0 0).add (w0 1)).add (w0 2)
  have PD0:AnalyticAt ℝ (PD Q) h:=by unfold PD;fun_prop
  have DD0:AnalyticAt ℝ (DD Q (horizonM Q h)) h:=by unfold DD;fun_prop
  have AA:AnalyticAt ℝ (fun r=>DD Q (horizonM Q h) r/horizonA Q h r) h:=DD0.div A A0.ne'
  have L:AnalyticAt ℝ (fun r=>DD Q (horizonM Q h) r/horizonA Q h r-(r-h)/r) h:=
    AA.sub ((R.sub analyticAt_const).div R hp.ne')
  refine ⟨real_analytic_complex A,real_analytic_complex P,real_analytic_complex ?_,
    real_analytic_complex AA,real_analytic_complex (PD0.div P P0.ne'),real_analytic_complex ?_,
    fun i=>real_analytic_complex ?_,fun i=>analyticAt_const,fun i=>real_analytic_complex ?_,
    fun i=>real_analytic_complex ?_,real_analytic_complex L,fun i=>real_analytic_complex ?_⟩
  · exact ((R.pow 2).mul P).div A A0.ne'
  · unfold WD;fun_prop
  · unfold XD;fun_prop
  · exact analyticAt_const.div ((B i).pow 2) (pow_ne_zero 2 (B0 i).ne')
  · exact (analyticAt_const.mul (B i)).div P P0.ne'
  · apply L.sub
    exact (((analyticAt_const.mul R).mul (R.sub analyticAt_const))).div (B i) (B0 i).ne'
theorem hor_gamma_positive{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):
    0<PD Q h/pPoly Q h:=by
  unfold PD c w
  positivity [Ppos hp qp,Bpos hp qp 0,Bpos hp qp 1,Bpos hp qp 2]
theorem complex_quadratic_nozero{x y:ℝ}(hx:0<x)(hy:0<y){s:ℂ}(hs:0<s.re):
    -(x:ℂ)-(y:ℂ)*s^2≠0:=by
  intro Z
  have I:=congrArg Complex.im Z
  norm_num [Complex.sub_im,Complex.mul_im,Complex.mul_re,pow_two] at I
  have S:s.im=0:=by
    have E:=I.resolve_left hy.ne'
    have A:2*s.re*s.im=0:=by linear_combination E
    exact (mul_eq_zero.mp A).resolve_left (mul_ne_zero (by norm_num) hs.ne')
  have R:=congrArg Complex.re Z
  norm_num [Complex.sub_re,Complex.mul_re,Complex.mul_im,pow_two,S] at R
  have P:0≤y*s.re*s.re:=by positivity
  linarith
theorem true_hor_det_nonzero{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0):
    horDet (physicalHor Q h h) s (Complex.I*(k:ℂ))≠0:=by
  have α:=(horizon_coefficients hp qp temp s).1
  unfold horDet;rw [α]
  dsimp [physicalHor]
  rw [mul_pow,Complex.I_sq]
  have E:1*(-1*(k:ℂ)^2)/(pPoly Q h:ℂ)-(PD Q h/pPoly Q h:ℝ)*s^2/(horizonA Q h h:ℂ)=
      -((k^2/pPoly Q h:ℝ):ℂ)-((PD Q h/pPoly Q h/horizonA Q h h:ℝ):ℂ)*s^2:=by
    push_cast;ring
  rw [E]
  exact complex_quadratic_nozero (div_pos (sq_pos_of_ne_zero hk) (Ppos hp qp))
    (div_pos (hor_gamma_positive hp qp) (horizonA_pos hp qp temp)) hs
#print axioms actual_hor_analytic
#print axioms true_hor_det_nonzero
end AdS5CFT4.Gauge.STULongDual
