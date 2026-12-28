import AdS5CFT4.Gauge.STULongFuchsTortoise
import AdS5CFT4.Gauge.STULongHorizon
/-! The actual static gauge perturbation pulled into the
original ingoing EF frame. Its apparent U/x pole is removable
because the exact metric horizon seed has U(0)=0. All resulting
metric components are analytic across the horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.FuchsTaylor
def horizonBlack(Q:Charge)(h r:ℝ):ℝ:=horizonA Q h r/(rootP Q r)^4
theorem horizon_black_factor(Q:Charge){h:ℝ}(hp:0<h)(r:ℝ):
    fEF Q (horizonM Q h) 1 r=(r-h)*horizonBlack Q h r:=by
  unfold fEF horizonBlack
  rw [show Moduli.STU.D Q (horizonM Q h) r=aPoly Q (horizonM Q h) r by rfl,horizon_factor Q hp r,one_pow,one_mul,mul_div_assoc]
theorem horizon_black_analytic{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):
    AnalyticAt ℝ (horizonBlack Q h) h:=by
  have A:AnalyticAt ℝ (horizonA Q h) h:=by unfold horizonA;fun_prop
  exact A.div ((root_analytic hp qp).pow 4) (pow_ne_zero _ (root_pos Q h).ne')
theorem horizon_black_positive{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):0<horizonBlack Q h h:=
  div_pos (horizonA_pos hp qp temp) (pow_pos (root_pos Q h) 4)
theorem physical_horizon_black_nonzero{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):horizonBlack Q h r≠0:=by
  have A:=physical_ap hp hr qp temp
  rw [horizon_factor Q hp r] at A
  exact (div_pos (pos_of_mul_pos_right A (sub_pos.mpr hr).le) (pow_pos (root_pos Q r) 4)).ne'
theorem regular_metric_analytic{R c f:ℝ→ℝ}{u v w:ℝ→ℂ}
    (HR:AnalyticAt ℝ R 0)(HC:AnalyticAt ℝ c 0)(HF:AnalyticAt ℝ f 0)
    (HU:AnalyticAt ℝ u 0)(HV:AnalyticAt ℝ v 0)(HW:AnalyticAt ℝ w 0)(i j:N):
    AnalyticAt ℝ (fun x=>regularPert (R x) (c x) (f x) (u x) (v x) (w x) i j) 0:=by
  have R0:=real_analytic_complex HR
  have C0:=real_analytic_complex HC
  have F0:=real_analytic_complex HF
  fin_cases i <;>fin_cases j <;>norm_num [regularPert] <;>fun_prop
theorem scaled_ef(R c f:ℝ)(E u v w:ℂ):
    efPert R c f (E*u) (E*v) (E*w)=E • efPert R c f u v w:=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [efPert,Matrix.smul_apply,smul_eq_mul] <;>ring
def efRegularRead(Q:Charge)(h:ℝ)(s:ℂ)(y:ℝ→State15)(P:ℝ→ℝ)(q:ℝ→ℂ)(x:ℝ):Matrix N N ℂ:=
  let r:=h+x
  let E:=regularPhase s P x
  let F:=horizonBlack Q h r
  regularPert (rootP Q r) (cEF Q r) (fEF Q (horizonM Q h) 1 r)
    (E*q x/F) (E*y x 1/F) (E*(x:ℂ)*y x 2)
theorem actual_ef_read_analytic{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)
    {y:ℝ→State15}{P:ℝ→ℝ}{q:ℝ→ℂ}
    (Y:AnalyticAt ℝ y 0)(H:AnalyticAt ℝ P 0)(D:AnalyticAt ℝ q 0)(i j:N):
    AnalyticAt ℝ (fun x=>efRegularRead Q h s y P q x i j) 0:=by
  have T:AnalyticAt ℝ (fun x:ℝ=>h+x) 0:=analyticAt_const.add analyticAt_id
  have AR:AnalyticAt ℝ (rootP Q) (h+0):=by simpa using root_analytic hp qp
  have R:AnalyticAt ℝ (fun x=>rootP Q (h+x)) 0:=AR.comp T
  have AG:AnalyticAt ℝ (horizonBlack Q h) (h+0):=by simpa using horizon_black_analytic hp qp
  have A:AnalyticAt ℝ (fun x=>horizonBlack Q h (h+x)) 0:=AG.comp T
  have A0:horizonBlack Q h (h+0)≠0:=by simpa using (horizon_black_positive hp qp temp).ne'
  have R0:rootP Q (h+0)≠0:=by simpa using (root_pos Q h).ne'
  have C:AnalyticAt ℝ (fun x=>cEF Q (h+x)) 0:=T.div R R0
  have F:AnalyticAt ℝ (fun x=>fEF Q (horizonM Q h) 1 (h+x)) 0:=by
    simp_rw [horizon_black_factor Q hp]
    simp only [add_sub_cancel_left]
    exact (show AnalyticAt ℝ (fun x:ℝ=>x) 0 from analyticAt_id).mul A
  have E:=regular_phase_analytic s H
  have A1:=real_analytic_complex A
  have A2:((horizonBlack Q h (h+0):ℝ):ℂ)≠0:=ofReal_ne_zero.mpr A0
  exact regular_metric_analytic R C F ((E.mul D).div A1 A2)
    ((E.mul (analyticAt_pi_iff.mp Y 1)).div A1 A2)
    ((E.mul (real_analytic_complex analyticAt_id)).mul (analyticAt_pi_iff.mp Y 2)) i j
#print axioms actual_ef_read_analytic
end AdS5CFT4.Gauge.STULongDual
