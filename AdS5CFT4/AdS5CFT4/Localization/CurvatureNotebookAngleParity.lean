import AdS5CFT4.Localization.CurvatureNotebookAngleRatios
import AdS5CFT4.Localization.CurvatureAngleFunctionJet
/-! Actual half-period parity of the full inner-circle
coefficient measurements, not a formal term substitution.
A common translation of the two circles will make the true
first angular coefficient integrate to zero. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (z zinv w jac zinv_inv)
open AdS5CFT4.Localization.CuspLaurent (char char_shift)
open AdS5CFT4.Localization.SchurGas (circle)

lemma z_half (t:ℝ):z (t+1/2)= -z t:=by
  unfold z char
  push_cast
  rw [show (1:ℂ)*(2*π*I)*((t:ℂ)+1/2)=
    (1:ℂ)*(2*π*I)*(t:ℂ)+π*I by ring,Complex.exp_add,Complex.exp_pi_mul_I]
  ring
lemma zinv_half (t:ℝ):zinv (t+1/2)= -zinv t:=by rw [zinv_inv,z_half,inv_neg,←zinv_inv]
lemma w_half (t:ℝ):w (t+1/2)= -w t:=by unfold w;rw [z_half,zinv_half];ring
lemma jac_half (t:ℝ):jac (t+1/2)= -jac t:=by unfold jac;rw [z_half,zinv_half];ring
lemma z_periodic:Function.Periodic z 1:=by intro t;unfold z;rw [char_shift]
lemma inner_half (t:ℝ):inner (t+1/2)= -inner t:=by unfold inner;rw [z_half];ring
lemma inner_periodic:Function.Periodic inner 1:=by intro t;unfold inner;rw [z_periodic]
lemma innerU_half (t:ℝ):innerU (t+1/2)= -innerU t:=by unfold innerU;rw [inner_half,inv_neg];ring
lemma innerJ_half (t:ℝ):innerJ (t+1/2)= -innerJ t:=by unfold innerJ;rw [inner_half,inv_neg];ring
lemma tiltV_half (t:ℝ):tiltV (t+1/2)= -tiltV t:=by unfold tiltV;rw [innerJ_half];ring
lemma innerU_periodic:Function.Periodic innerU 1:=by intro t;unfold innerU;rw [inner_periodic]
lemma innerJ_periodic:Function.Periodic innerJ 1:=by intro t;unfold innerJ;rw [inner_periodic]
lemma tiltV_periodic:Function.Periodic tiltV 1:=by intro t;unfold tiltV;rw [innerJ_periodic]
lemma sinhRatio_even(z:ℂ):sinhRatio (-z)=sinhRatio z:=by
  unfold sinhRatio
  rw [neg_sq,neg_neg]
  ring
lemma baseNormalized_half (g t:ℝ):baseNormalized g (t+1/2)= -baseNormalized g t:=by
  unfold baseNormalized
  rw [innerU_half,show 2*π*(g:ℂ)*(-innerU t)=-(2*π*(g:ℂ)*innerU t) by ring,sinhRatio_even]
  ring
lemma baseNormalized_periodic(g:ℝ):Function.Periodic (baseNormalized g) 1:=by
  intro t;unfold baseNormalized;rw [innerU_periodic]
lemma projectionWeight_half (t s:ℝ):projectionWeight (t+1/2) (s+1/2)=projectionWeight t s:=by
  unfold projectionWeight
  rw [inner_half,z_half,show -z t-(-inner s)= -(z t-inner s) by ring,neg_div_neg_eq]
lemma projectionWeight_periodic_t(s:ℝ):Function.Periodic (fun t=>projectionWeight t s) 1:=by
  intro t;unfold projectionWeight;dsimp only;rw [z_periodic]
lemma projectionWeight_periodic_s(t:ℝ):Function.Periodic (projectionWeight t) 1:=by
  intro s;unfold projectionWeight;rw [inner_periodic]

theorem circle_shift_integral(f:ℝ→ℂ)(F:Function.Periodic f 1)(a:ℝ):
    (∫t,f (t+a) ∂circle)=∫t,f t ∂circle:=by
  unfold circle
  rw [←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right]
  have H:=F.intervalIntegral_add_eq a 0
  convert H using 2 <;>ring

lemma qS_shift(p:Point)(s:ℝ):qS (halfShift p) (s+1/2)=qS p s:=projectionWeight_half _ _
lemma qA_shift(p:Point)(s:ℝ):qA (halfShift p) (s+1/2)= -(qA p s):=inner_half s
lemma qB_shift(p:Point)(s:ℝ):qB (halfShift p) (s+1/2)=qB p s:=by unfold qB;rw [inner_half,neg_sq]
lemma qS_per(p:Point):Function.Periodic (qS p) 1:=projectionWeight_periodic_s _
lemma qA_per(p:Point):Function.Periodic (qA p) 1:=inner_periodic
lemma qB_per(p:Point):Function.Periodic (qB p) 1:=by intro s;unfold qB;rw [inner_periodic]

lemma qWeight_shift(g:ℝ)(Q:Point→ℝ→ℂ)(δ:ℂ)
    (P:∀p s,Q (halfShift p) (s+1/2)=δ*Q p s)(p:Point)(s:ℝ):
    qWeight g Q (halfShift p) (s+1/2)= -δ*qWeight g Q p s:=by
  unfold qWeight
  rw [baseNormalized_half,P]
  ring
lemma qWeight_per(g:ℝ)(Q:Point→ℝ→ℂ)(V:∀p,Function.Periodic (Q p) 1)(p:Point):
    Function.Periodic (qWeight g Q p) 1:=(baseNormalized_periodic g).mul (V p)

lemma q0_shift(g:ℝ)(Q:Point→ℝ→ℂ)(δ:ℂ)
    (P:∀p s,Q (halfShift p) (s+1/2)=δ*Q p s)(V:∀p,Function.Periodic (Q p) 1)(p:Point):
    q0 g Q (halfShift p)= -δ*q0 g Q p:=by
  have H:=circle_shift_integral (qWeight g Q (halfShift p)) (qWeight_per g Q V _) (1/2)
  simp_rw [qWeight_shift g Q δ P] at H
  rw [integral_const_mul] at H
  exact H.symm

lemma q1_shift(g:ℝ)(Q:Point→ℝ→ℂ)(δ:ℂ)
    (P:∀p s,Q (halfShift p) (s+1/2)=δ*Q p s)(V:∀p,Function.Periodic (Q p) 1)(p:Point):
    q1 g Q (halfShift p)=δ*q1 g Q p:=by
  have F:Function.Periodic (fun s=>qWeight g Q (halfShift p) s*tiltV s) 1:=
    (qWeight_per g Q V _).mul tiltV_periodic
  have H:=circle_shift_integral _ F (1/2)
  have E(s:ℝ):qWeight g Q (halfShift p) (s+1/2)*tiltV (s+1/2)=δ*(qWeight g Q p s*tiltV s):=by
    rw [qWeight_shift g Q δ P,tiltV_half];ring
  simp_rw [E,integral_const_mul] at H
  exact H.symm

lemma q2_shift(g:ℝ)(Q:Point→ℝ→ℂ)(δ:ℂ)
    (P:∀p s,Q (halfShift p) (s+1/2)=δ*Q p s)(V:∀p,Function.Periodic (Q p) 1)(p:Point):
    q2 g Q (halfShift p)= -δ*q2 g Q p:=by
  have F:Function.Periodic (fun s=>qWeight g Q (halfShift p) s*(tiltV s)^2/2) 1:=by
    intro s
    dsimp only
    rw [qWeight_per g Q V _,tiltV_periodic]
  have H:=circle_shift_integral _ F (1/2)
  have E(s:ℝ):qWeight g Q (halfShift p) (s+1/2)*(tiltV (s+1/2))^2/2=
      -δ*(qWeight g Q p s*(tiltV s)^2/2):=by
    rw [qWeight_shift g Q δ P,tiltV_half,neg_sq];ring
  simp_rw [E,integral_const_mul] at H
  exact H.symm

lemma qA1_zero(g:ℝ)(p:Point):q1 g qA p=0:=by
  have H:=q1_shift g qA (-1) (by simpa using qA_shift) qA_per p
  change q1 g qA p=(-1:ℂ)*q1 g qA p at H
  linear_combination (1/2:ℂ)*H

lemma qB0_zero(g:ℝ)(p:Point):q0 g qB p=0:=by
  have H:=q0_shift g qB 1 (by simpa using qB_shift) qB_per p
  change q0 g qB p= -(1:ℂ)*q0 g qB p at H
  linear_combination (1/2:ℂ)*H

lemma qB2_zero(g:ℝ)(p:Point):q2 g qB p=0:=by
  have H:=q2_shift g qB 1 (by simpa using qB_shift) qB_per p
  change q2 g qB p= -(1:ℂ)*q2 g qB p at H
  linear_combination (1/2:ℂ)*H

def nqJet(g:ℝ)(Q:Point→ℝ→ℂ):FuncJet:=⟨nq0 g Q,nq1 g Q,nq2 g Q⟩
lemma nqJet_cont(Q:Point→ℝ→ℂ)(C:Continuous (Function.uncurry Q)):
    JointContinuous (fun g=>nqJet g Q):=⟨nq0_cont Q C,nq1_cont Q C,nq2_cont Q C⟩

lemma nq_parity(g:ℝ)(Q:Point→ℝ→ℂ)
    (P:∀p s,Q (halfShift p) (s+1/2)=Q p s)(V:∀p,Function.Periodic (Q p) 1):
    JetParity (nqJet g Q) (-1):=by
  have A:=q0_shift g Q 1 (by simpa using P) V
  have B:=q1_shift g Q 1 (by simpa using P) V
  have C:=q2_shift g Q 1 (by simpa using P) V
  have D:=q2_shift g qA (-1) (by simpa using qA_shift) qA_per
  constructor <;> intro p
  · unfold nqJet nq0
    exact A p
  · unfold nqJet nq1
    dsimp only
    rw [qA1_zero,qA1_zero,A,B]
    ring
  · unfold nqJet nq2
    dsimp only
    rw [qA1_zero,qA1_zero,A,B,C,D]
    ring

#print axioms circle_shift_integral
#print axioms nq_parity
end AdS5CFT4.Localization.CurvatureNotebookBessel
