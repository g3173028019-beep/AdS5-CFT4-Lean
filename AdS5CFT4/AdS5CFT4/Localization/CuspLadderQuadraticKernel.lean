import AdS5CFT4.Localization.CuspLadderMeasuredObservable
import AdS5CFT4.Localization.CuspLadderAngleContinuity
/-! Uniform pointwise second-order remainder of the actual finite-angle
scalar rung as a function of 1−cos φ, integrated on the original real
trial norm. No formal small-angle expansion has been substituted. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.LadderFinite
open AdS5CFT4.Perturbative.CuspLadder

def dAngle(φ:ℝ):ℝ:=1-cos φ
def pSquared(x:ℝ):ℝ:=shape 0 x^2
def M0:ℝ:=1/256

lemma dAngle_nonneg(φ:ℝ):0 ≤ dAngle φ:=sub_nonneg.mpr (cos_le_one φ)
lemma pSquared_bound(x:ℝ):0 ≤ pSquared x ∧ pSquared x ≤ M0:=by
  have P:-1 < cos (0:ℝ):=by simp
  have H:=shape_bound P x
  have E:peak 0=1/16:=by norm_num [peak]
  rw [E] at H
  exact ⟨sq_nonneg _,by unfold pSquared M0; nlinarith [pow_le_pow_left₀ H.1 H.2 2]⟩
lemma pSquared_measurable:Measurable pSquared:=by
  have P:-1 < cos (0:ℝ):=by simp
  exact ((shape_cont P).pow 2).measurable

lemma true_angle_expansion(φ:ℝ)(P:-1 < cos φ)(x:ℝ):
    shape φ x=shape 0 x+8*dAngle φ*pSquared x+64*(dAngle φ)^2*pSquared x*shape φ x:=by
  have Q:-1 < cos (0:ℝ):=by simp
  have H:=shape_difference Q P x
  rw [cos_zero] at H
  change shape φ x-shape 0 x=8*dAngle φ*(shape 0 x*shape φ x) at H
  unfold pSquared
  linear_combination (1+8*dAngle φ*shape 0 x)*H

lemma true_angle_remainder(φ:ℝ)(P:0 ≤ cos φ)(x:ℝ):
    shape 0 x+8*dAngle φ*pSquared x ≤ shape φ x ∧
    shape φ x ≤ shape 0 x+8*dAngle φ*pSquared x+(dAngle φ)^2/32:=by
  have Q:-1 < cos φ:=by linarith
  have E:=true_angle_expansion φ Q x
  have A:=pSquared_bound x
  have B:=shape_bound Q x
  have C:peak φ ≤ 1/8:=by
    unfold peak
    apply (div_le_iff₀ (by linarith : 0 < 8*(1+cos φ))).2
    linarith
  have L:=mul_le_mul A.2 (B.2.trans C) B.1 (show 0 ≤ M0 by norm_num [M0])
  have U:=mul_le_mul_of_nonneg_left L (show 0 ≤ 64*(dAngle φ)^2 by positivity)
  have T:0 ≤ 64*(dAngle φ)^2*pSquared x*shape φ x:=mul_nonneg (mul_nonneg (by positivity) A.1) B.1
  constructor
  · linarith
  · unfold M0 at U
    nlinarith only [E,U]

theorem actual_potential_expansion(φ:ℝ)(P:0 ≤ cos φ)(F:Trial):
    potential 0 F+8*dAngle φ*trialMean F pSquared ≤ potential φ F ∧
    potential φ F ≤ potential 0 F+8*dAngle φ*trialMean F pSquared+(dAngle φ)^2/32:=by
  have Q:-1 < cos φ:=by linarith
  have R:-1 < cos (0:ℝ):=by simp
  let a:=8*dAngle φ
  let b:=(dAngle φ)^2/32
  have I:Integrable (fun x=>pSquared x*F.f x^2):=bounded_sq_int pSquared F.f M0 pSquared_measurable
    (continuous_iff_continuousAt.mpr (fun x=>(F.jet x).continuousAt)).measurable
    (fun x=>by rw [abs_of_nonneg (pSquared_bound x).1];exact (pSquared_bound x).2) F.norm_L1
  have J:Integrable (fun x=>(shape 0 x*F.f x^2)+a*(pSquared x*F.f x^2)):=
    (actual_potential_L1 R F).add (I.const_mul a)
  have L:Integrable (fun x=>(shape 0 x*F.f x^2)+a*(pSquared x*F.f x^2)+b*F.f x^2):=
    J.add (F.norm_L1.const_mul b)
  have H1:=integral_mono J (actual_potential_L1 Q F) (fun x=>by
    change shape 0 x*F.f x^2+a*(pSquared x*F.f x^2) ≤ shape φ x*F.f x^2
    have H:=mul_le_mul_of_nonneg_right (true_angle_remainder φ P x).1 (sq_nonneg (F.f x))
    change (shape 0 x+a*pSquared x)*F.f x^2 ≤ _ at H
    linarith only [H])
  have H2:=integral_mono (actual_potential_L1 Q F) L (fun x=>by
    change shape φ x*F.f x^2 ≤ shape 0 x*F.f x^2+a*(pSquared x*F.f x^2)+b*F.f x^2
    have H:=mul_le_mul_of_nonneg_right (true_angle_remainder φ P x).2 (sq_nonneg (F.f x))
    change _ ≤ (shape 0 x+a*pSquared x+b)*F.f x^2 at H
    linarith only [H])
  rw [integral_add (actual_potential_L1 R F) (I.const_mul a),integral_const_mul] at H1
  rw [integral_add J (F.norm_L1.const_mul b),integral_const_mul,
    integral_add (actual_potential_L1 R F) (I.const_mul a),integral_const_mul] at H2
  have N:0 < trialNorm F:=F.norm_pos
  constructor
  · change potential 0 F+a*trialMean F pSquared ≤ potential φ F
    unfold potential trialMean
    apply (le_div_iff₀ N).2
    change ((∫x,shape 0 x*F.f x^2)/trialNorm F+a*((∫x,pSquared x*F.f x^2)/trialNorm F))*trialNorm F ≤ _
    rw [add_mul,div_mul_cancel₀ _ N.ne',mul_assoc,div_mul_cancel₀ _ N.ne']
    exact H1
  · change potential φ F ≤ potential 0 F+a*trialMean F pSquared+b
    unfold potential trialMean
    apply (div_le_iff₀ N).2
    change _ ≤ (((∫x,shape 0 x*F.f x^2)/trialNorm F+a*((∫x,pSquared x*F.f x^2)/trialNorm F))+b)*trialNorm F
    rw [add_mul,add_mul,div_mul_cancel₀ _ N.ne',mul_assoc,div_mul_cancel₀ _ N.ne']
    exact H2

#print axioms true_angle_remainder
#print axioms actual_potential_expansion
end AdS5CFT4.Localization.LadderFinite
