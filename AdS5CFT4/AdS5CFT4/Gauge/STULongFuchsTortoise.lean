import AdS5CFT4.Gauge.STULongFuchsOriginalMode
import AdS5CFT4.Gauge.FuchsTaylorPrimitive
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
/-! Physical unequal-charge ingoing clock. The coefficient of
its genuine logarithmic horizon singularity is fixed by the
actual Hawking temperature; the remainder is an actual analytic
primitive of the divided difference of the metric coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.FuchsTaylor
def tortResidue(Q:Charge)(h r:ℝ):ℝ:=r*(rootP Q r)^3/horizonA Q h r
theorem root_analytic{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):
    AnalyticAt ℝ (rootP Q) h:=by
  have P:AnalyticAt ℝ (Moduli.STU.P Q) h:=by unfold Moduli.STU.P Moduli.STU.B;fun_prop
  unfold rootP
  exact ((P.log (Ppos hp qp)).div analyticAt_const (by norm_num: (6:ℝ)≠0)).rexp
theorem tort_residue_analytic{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):AnalyticAt ℝ (tortResidue Q h) h:=by
  have A:AnalyticAt ℝ (horizonA Q h) h:=by unfold horizonA;fun_prop
  exact (analyticAt_id.mul ((root_analytic hp qp).pow 3)).div A (horizonA_pos hp qp temp).ne'
theorem tort_residue_nu{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(s:ℂ):
    s*(tortResidue Q h h:ℂ)=horNu Q h s:=by
  unfold tortResidue horNu
  rw [root_three hp qp];rfl
theorem actual_tortoise_kernel{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    tortResidue Q h r/(r-h)=cEF Q r/fEF Q (horizonM Q h) 1 r:=by
  have rp:=hp.trans hr
  have A:=physical_ap hp hr qp temp
  rw [horizon_factor Q hp r] at A
  have A0:0<horizonA Q h r:=pos_of_mul_pos_right A (sub_pos.mpr hr).le
  have R:=root_pos Q r
  unfold tortResidue cEF fEF
  rw [show Moduli.STU.D Q (horizonM Q h) r=aPoly Q (horizonM Q h) r by rfl,horizon_factor Q hp r]
  field_simp [A0.ne',R.ne',(sub_pos.mpr hr).ne'] <;>ring
def physicalTortoise(Q:Charge)(h:ℝ)(P:ℝ→ℝ)(r:ℝ):ℝ:=tortResidue Q h h*Real.log (r-h)+P (r-h)
theorem actual_analytic_tortoise{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    ∃P:ℝ→ℝ,AnalyticAt ℝ P 0∧P 0=0∧∃δ>0,∀ r:ℝ, h < r → r < h+δ →
      HasDerivAt (physicalTortoise Q h P) (cEF Q r/fEF Q (horizonM Q h) 1 r) r:=by
  obtain ⟨q,H,δ,δp,E⟩:=analytic_divided_difference (tort_residue_analytic hp qp temp)
  obtain ⟨P,PA,P0,ε,εp,D⟩:=actual_analytic_primitive H
  refine ⟨P,PA,P0,min δ ε,lt_min δp εp,?_⟩
  intro r hr H
  have x0:0<r-h:=sub_pos.mpr hr
  have xs:r-h<min δ ε:=by linarith
  have xδ:‖r-h‖<δ:=by rw [Real.norm_eq_abs,abs_of_pos x0];exact xs.trans_le (min_le_left ..)
  have xε:‖r-h‖<ε:=by rw [Real.norm_eq_abs,abs_of_pos x0];exact xs.trans_le (min_le_right ..)
  have T:=D (r-h) xε
  rw [zero_add] at T
  have L:=((Real.hasDerivAt_log x0.ne').const_mul (tortResidue Q h h)).add T
  apply (L.comp_sub_const r h).congr_deriv
  rw [←actual_tortoise_kernel hp hr qp temp]
  have J:=E (r-h) xδ
  rw [show h+(r-h)=r by ring] at J
  rw [J,smul_eq_mul]
  field_simp [x0.ne'] <;>ring
def regularPhase(s:ℂ)(P:ℝ→ℝ)(x:ℝ):ℂ:=Complex.exp (-s*(P x:ℂ))
theorem regular_phase_analytic(s:ℂ){P:ℝ→ℝ}(H:AnalyticAt ℝ P 0):
    AnalyticAt ℝ (regularPhase s P) 0:=by
  unfold regularPhase
  exact (analyticAt_cexp.restrictScalars (𝕜:=ℝ)).comp (analyticAt_const.mul (real_analytic_complex H))
theorem actual_ingoing_phase{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(s:ℂ)(P:ℝ→ℝ)(x:ℝ):
    Complex.exp (-s*(physicalTortoise Q h P (h+x):ℂ))*frobPhase (horNu Q h s) x=regularPhase s P x:=by
  unfold physicalTortoise frobPhase regularPhase
  rw [show h+x-h=x by ring,←Complex.exp_add,←tort_residue_nu hp qp s]
  congr 1
  push_cast
  ring
#print axioms actual_analytic_tortoise
#print axioms actual_ingoing_phase
end AdS5CFT4.Gauge.STULongDual
