import AdS5CFT4.Localization.CuspLadderBirmanPhysical
import AdS5CFT4.Localization.CuspLadderGreenL1
/-! The positive Fredholm solution is an actual admissible original
whole-line Trial, with two classical derivatives and its true L²
gradient. No regularity or spectral-domain membership is assumed
from the integral eigenvector. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderBirman
open AdS5CFT4.Perturbative.CuspLadder (Trial shape shapeMass shape_pos shape_bound shape_cont)

structure PositiveState(κ φ a:ℝ) where
  trial:Trial
  positive:∀x,0<trial.f x
  second:∀x,HasDerivAt trial.v ((a^2-κ*shape φ x)*trial.f x) x
  derivative_bound:∀x,|trial.v x| ≤ a*trial.f x

theorem physical_positive_state{κ φ:ℝ}(K:0<κ)(P:0<φ)(Q:φ<π):
    ∃a:ℝ,0<a ∧ a≤κ*shapeMass φ/2 ∧ physicalNorm φ P Q a=2*a/(κ*shapeMass φ) ∧ Nonempty (PositiveState κ φ a):=by
  rcases physical_fredholm_solution K P Q with ⟨a,M,A,B,N,M0,F,C,H,E⟩
  let h:=drive κ φ F
  let v:=Green.slope a h
  have I:Integrable h:=drive_integrable K P Q C H
  have HC:Continuous h:=drive_cont (physical_cos P Q) C
  have HP(x:ℝ):0<h x:=drive_pos K (physical_cos P Q) (fun x=>(H x).1) x
  have EF:F=Green.value a h:=funext E
  have F1:∀x,HasDerivAt F (v x) x:=by
    intro x
    rw [EF]
    exact Green.value_jet A HC I x
  have F2:∀x,HasDerivAt v ((a^2-κ*shape φ x)*F x) x:=by
    intro x
    apply (Green.slope_jet A HC I x).congr_deriv
    rw [←EF]
    unfold h drive
    ring
  have VB(x:ℝ):|v x|≤a*F x:=by
    rw [EF]
    exact Green.positive_slope_bound A (fun y=>(HP y).le) I x
  have FI:Integrable F:=by rw [EF];exact Green.value_integrable A HC I
  have SQ:Integrable (fun x=>F x^2):=by
    apply (FI.const_mul M).mono' (C.pow 2).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖F x^2‖≤M*F x
    rw [Real.norm_of_nonneg (sq_nonneg _),pow_two]
    exact mul_le_mul_of_nonneg_right (H x).2 (H x).1.le
  have VC:Continuous v:=continuous_iff_continuousAt.mpr (fun x=>(F2 x).continuousAt)
  have VS:Integrable (fun x=>v x^2):=by
    apply (SQ.const_mul (a^2)).mono' (VC.pow 2).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖v x^2‖≤a^2*F x^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have Z:=pow_le_pow_left₀ (abs_nonneg _) (VB x) 2
    simpa only [sq_abs,mul_pow] using Z
  have FN:0<∫x,F x^2:=by
    apply (integral_pos_iff_support_of_nonneg (fun x=>sq_nonneg (F x)) SQ).2
    have R:Function.support (fun x=>F x^2)=univ:=by
      ext x
      simp [Function.support,(H x).1.ne']
    rw [R,Real.volume_univ]
    simp
  let T:Trial:=⟨F,v,F1,SQ,VS,FN⟩
  exact ⟨a,A,B,N,⟨⟨T,fun x=>(H x).1,F2,VB⟩⟩⟩

def logSlope{κ φ a:ℝ}(S:PositiveState κ φ a)(x:ℝ):ℝ:= -S.trial.v x/S.trial.f x

def riccati{κ φ a:ℝ}(S:PositiveState κ φ a)(x:ℝ):ℝ:=
  logSlope S x^2-a^2+κ*shape φ x

lemma log_slope_jet{κ φ a:ℝ}(S:PositiveState κ φ a)(x:ℝ):
    HasDerivAt (logSlope S) (riccati S x) x:=by
  have L:=((S.second x).neg.div (S.trial.jet x) (S.positive x).ne')
  unfold riccati logSlope
  convert L using 1
  simp only [Pi.neg_apply]
  field_simp [(S.positive x).ne'] <;>ring

lemma log_slope_bound{κ φ a:ℝ}(A:0<a)(S:PositiveState κ φ a)(x:ℝ):
    |logSlope S x| ≤ a:=by
  unfold logSlope
  rw [abs_div,abs_neg,abs_of_pos (S.positive x)]
  exact (div_le_iff₀ (S.positive x)).2 (S.derivative_bound x)

lemma riccati_bound{κ φ a:ℝ}(K:0<κ)(P:-1<cos φ)(A:0<a)(S:PositiveState κ φ a)(x:ℝ):
    |riccati S x| ≤ a^2+κ*AdS5CFT4.Perturbative.CuspLadder.peak φ:=by
  have E:logSlope S x^2≤a^2:=by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (log_slope_bound A S x) 2
  have Z:0≤κ*shape φ x:=mul_nonneg K.le (shape_bound P x).1
  have U:=mul_le_mul_of_nonneg_left (shape_bound P x).2 K.le
  unfold riccati
  rw [abs_le]
  constructor <;>linarith [sq_nonneg (logSlope S x),sq_nonneg a]

#print axioms physical_positive_state
#print axioms log_slope_jet
end AdS5CFT4.Localization.LadderBirman
