import AdS5CFT4.Gauge.RNChargedThermalIRCompact
import AdS5CFT4.SUSY.GaussEquation
/-! Genuine analytic solution of the new charged finite-temperature
AdS₂ radial equation. Reuse only the previously verified mathematical
ordinary ₂F₁ series and its first/second jets. For imaginary s=-iω,
the lower Gauss parameter 1+Rs/b has positive real part, hence no
denominator resonance. No conjectured series convergence. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNChargedThermalIR
open Complex Real Filter Set FormalMultilinearSeries
open AdS5CFT4.Gauge.RNVector.IR (radius2)
open AdS5CFT4.SUSY.Blocks (ScalarSeries gauss Regular slope gauss_radius gauss_ode slope_deriv slope_radius)
open scoped Topology ENNReal

def series(h:ℂ)(e:ℝ)(σ:ℂ):ScalarSeries:=
  gauss h (h+σ+2*I*(e:ℝ)) (1+σ)
def F(h:ℂ)(e:ℝ)(σ:ℂ)(x:ℝ):ℂ:=(series h e σ).sum (x:ℂ)
def F1(h:ℂ)(e:ℝ)(σ:ℂ)(x:ℝ):ℂ:=(slope (series h e σ)).sum (x:ℂ)
def F2(h:ℂ)(e:ℝ)(σ:ℂ)(x:ℝ):ℂ:=(slope (slope (series h e σ))).sum (x:ℂ)

theorem regular_sigma {L b:ℝ}(hl:0<L)(hb:0<b){s:ℂ}(hs:0≤s.re):
    Regular (1+sigma L b s):=by
  intro n E
  have J:=congrArg Complex.re E
  simp [sigma,Complex.mul_re] at J
  have h:0<radius2 L/b:=by unfold radius2;positivity
  nlinarith [mul_nonneg h.le hs,show 0≤(n:ℝ) by positivity]

theorem disk_norm {x:ℝ}(hl:-1<x)(hx:x<1):‖(x:ℂ)‖ₑ<1:=by
  have H:‖(x:ℂ)‖<1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_lt];exact ⟨hl,hx⟩
  rw [eNorm_eq_nnNorm,←ENNReal.coe_one,ENNReal.coe_lt_coe]
  exact_mod_cast H

theorem actual_F_jets(h:ℂ)(e:ℝ){σ:ℂ}(reg:Regular (1+σ)){x:ℝ}(hl:-1<x)(hx:x<1):
    HasDerivAt (F h e σ) (F1 h e σ x) x ∧
    HasDerivAt (F1 h e σ) (F2 h e σ x) x ∧
    gaussOp h e σ x (F h e σ x) (F1 h e σ x) (F2 h e σ x)=0:=by
  have R:‖(x:ℂ)‖ₑ<(series h e σ).radius:=(disk_norm hl hx).trans_le (gauss_radius _ _ _ reg)
  refine ⟨(slope_deriv _ R).comp_ofReal,(slope_deriv _ (R.trans_le (slope_radius _))).comp_ofReal,?_⟩
  have J:=gauss_ode h (h+σ+2*I*(e:ℝ)) (1+σ) reg (disk_norm hl hx)
  change (x:ℂ)*(1-(x:ℂ))*F2 h e σ x+((1+σ)-(h+(h+σ+2*I*(e:ℝ))+1)*(x:ℂ))*F1 h e σ x-
    h*(h+σ+2*I*(e:ℝ))*F h e σ x=0 at J
  unfold gaussOp
  push_cast
  linear_combination J

theorem F_horizon(h:ℂ)(e:ℝ)(σ:ℂ):F h e σ 0=1:=by
  unfold F series
  rw [Complex.ofReal_zero]
  exact AdS5CFT4.SUSY.Blocks.gauss_normalization _ _ _

def Qcompact(h:ℂ)(e:ℝ)(σ:ℂ):ℝ→ℂ:=liftMode h (F h e σ)
def Qcompact1(h:ℂ)(e:ℝ)(σ:ℂ):ℝ→ℂ:=lift1 h (F h e σ) (F1 h e σ)
def Qcompact2(h:ℂ)(e:ℝ)(σ:ℂ)(x:ℝ):ℂ:=lift2 h x (F h e σ x) (F1 h e σ x) (F2 h e σ x)

theorem actual_Qcompact {m e:ℝ}{h σ:ℂ}(reg:Regular (1+σ))(hh:indicial m e h=0)
    {x:ℝ}(hl:-1<x)(hx:x<1):
    HasDerivAt (Qcompact h e σ) (Qcompact1 h e σ x) x ∧
    HasDerivAt (Qcompact1 h e σ) (Qcompact2 h e σ x) x ∧
    compactOp m e σ x (Qcompact h e σ x) (Qcompact1 h e σ x) (Qcompact2 h e σ x)=0:=by
  have J:=actual_F_jets h e reg hl hx
  have K:=lift_jets h hx J.1 J.2.1
  refine ⟨K.1,K.2,?_⟩
  unfold Qcompact Qcompact1 Qcompact2 liftMode lift1
  rw [actual_gauss_factor hx hh,J.2.2,mul_zero]

theorem actual_Qhorizon(h:ℂ)(e:ℝ)(σ:ℂ):Qcompact h e σ 0=1:=by
  simp [Qcompact,liftMode,base,F_horizon]

#print axioms regular_sigma
#print axioms actual_F_jets
#print axioms actual_Qcompact
#print axioms actual_Qhorizon
end AdS5CFT4.Gauge.RNChargedThermalIR
