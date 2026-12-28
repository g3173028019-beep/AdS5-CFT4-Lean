import AdS5CFT4.SUSY.MarginalQGTModular

/-! Circular marginal response gives a physical
positive/negative orientation decomposition of the
quantum metric and Berry curvature. The actual modular
phase rule selects opposite charged transition channels
at the order-three fixed point. An orientation-preserving
rotation does not itself force zero Berry curvature. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalQGT
open ModularSpectrum Complex Real Finset
open scoped ComplexConjugate
variable {I:Type*}[Fintype I][DecidableEq I]

def circPlus(x y:I→ℂ):I→ℂ:=fun i=>x i-Complex.I*y i
def circMinus(x y:I→ℂ):I→ℂ:=fun i=>x i+Complex.I*y i

lemma plus_norm_identity(x y:ℂ):
    ‖x-Complex.I*y‖^2=‖x‖^2+‖y‖^2+2*(conj x*y).im:=by
  rw [←normSq_eq_norm_sq,←normSq_eq_norm_sq,←normSq_eq_norm_sq]
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  ring

lemma minus_norm_identity(x y:ℂ):
    ‖x+Complex.I*y‖^2=‖x‖^2+‖y‖^2-2*(conj x*y).im:=by
  rw [←normSq_eq_norm_sq,←normSq_eq_norm_sq,←normSq_eq_norm_sq]
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

theorem metric_circ_plus(a:I)(x y:I→ℂ):
    metric a (circPlus x y) (circPlus x y)=metric a x x+metric a y y+curvature a x y:=by
  rw [metric_diag,metric_diag,metric_diag]
  unfold circPlus curvature tensor
  simp_rw [plus_norm_identity,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [Complex.im_sum]

theorem metric_circ_minus(a:I)(x y:I→ℂ):
    metric a (circMinus x y) (circMinus x y)=metric a x x+metric a y y-curvature a x y:=by
  rw [metric_diag,metric_diag,metric_diag]
  unfold circMinus curvature tensor
  simp_rw [minus_norm_identity,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [Complex.im_sum]

lemma response_plus_source(a:I)(E:I→ℝ)(V:Source I)(i:I):
    circPlus (response a E V 1) (response a E V Complex.I) i=
      chargedPlus V i a/((E a-E i:ℝ):ℂ):=by
  unfold circPlus response chargedPlus
  rw [sub_div,mul_div_assoc]

lemma response_minus_source(a:I)(E:I→ℝ)(V:Source I)(i:I):
    circMinus (response a E V 1) (response a E V Complex.I) i=
      chargedMinus V i a/((E a-E i:ℝ):ℂ):=by
  unfold circMinus response chargedMinus
  rw [add_div,mul_div_assoc]

theorem actual_ST_plus_selection(a:I)(E:I→ℝ)(V:Source I)(u:I→ℂ)
    (C:Covariant V u (-1) rho)(i:I)(H:u i-slope (-1) rho*u a≠0):
    circPlus (response a E V 1) (response a E V Complex.I) i=0:=by
  rw [response_plus_source,mul_eq_zero.mp (STinv_plus V u C i a) |>.resolve_left H,zero_div]

theorem actual_ST_minus_selection(a:I)(E:I→ℝ)(V:Source I)(u:I→ℂ)
    (C:Covariant V u (-1) rho)(i:I)(H:u i-star (slope (-1) rho)*u a≠0):
    circMinus (response a E V 1) (response a E V Complex.I) i=0:=by
  rw [response_minus_source,mul_eq_zero.mp (STinv_minus V u C i a) |>.resolve_left H,zero_div]

def sourceMetric(a:I)(E:I→ℝ)(V:Source I):ℝ:=(sourceTensor a E V 1 1).re
def sourceCurvature(a:I)(E:I→ℝ)(V:Source I):ℝ:=2*(sourceTensor a E V 1 Complex.I).im

def plusMass(a:I)(E:I→ℝ)(V:Source I):ℝ:=
  metric a (circPlus (response a E V 1) (response a E V Complex.I))
    (circPlus (response a E V 1) (response a E V Complex.I))
def minusMass(a:I)(E:I→ℝ)(V:Source I):ℝ:=
  metric a (circMinus (response a E V 1) (response a E V Complex.I))
    (circMinus (response a E V 1) (response a E V Complex.I))

theorem actual_ST_metric_curvature(a:I)(E:I→ℝ)(V:Source I)(u:I→ℂ)
    (C:Covariant V u (-1) rho)(U:∀i,conj (u i)*u i=1):
    plusMass a E V=2*sourceMetric a E V+sourceCurvature a E V∧
      minusMass a E V=2*sourceMetric a E V-sourceCurvature a E V ∧
      |sourceCurvature a E V|≤2*sourceMetric a E V:=by
  have H:metric a (response a E V 1) (response a E V 1)=
      metric a (response a E V Complex.I) (response a E V Complex.I):=
    (actual_ST_qgt_isotropy a E V u C U).1
  have P:plusMass a E V=2*sourceMetric a E V+sourceCurvature a E V:=by
    unfold plusMass
    rw [metric_circ_plus,←H]
    unfold sourceMetric sourceCurvature sourceTensor metric curvature
    ring
  have Q:minusMass a E V=2*sourceMetric a E V-sourceCurvature a E V:=by
    unfold minusMass
    rw [metric_circ_minus,←H]
    unfold sourceMetric sourceCurvature sourceTensor metric curvature
    ring
  refine ⟨P,Q,?_⟩
  apply abs_le.mpr
  have A:0≤plusMass a E V:=metric_nonneg _ _
  have B:0≤minusMass a E V:=metric_nonneg _ _
  rw [P] at A
  rw [Q] at B
  constructor <;>linarith

#print axioms metric_circ_plus
#print axioms actual_ST_plus_selection
#print axioms actual_ST_metric_curvature
end AdS5CFT4.SUSY.MarginalQGT
