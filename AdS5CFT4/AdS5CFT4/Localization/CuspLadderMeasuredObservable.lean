import AdS5CFT4.Localization.CuspLadderGroundGap
/-! Control of a bounded measured observable in a genuine nearby
minimizing trial by its value in the exact zero-angle ground probability
law. The arbitrary positive parameter η allows a second-order energy
remainder without assuming differentiability of the ground eigenstate. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.LadderFinite
open AdS5CFT4.Perturbative.CuspLadder

def groundMean(v:ℝ)(w:ℝ→ℝ):ℝ:=(∫x,w x*ground v x^2)/(∫x,ground v x^2)
def trialMean(F:Trial)(w:ℝ→ℝ):ℝ:=(∫x,w x*F.f x^2)/trialNorm F

lemma bounded_sq_int(w f:ℝ→ℝ)(M:ℝ)(W:Measurable w)(F:Measurable f)
    (B:∀ x,|w x| ≤ M)(I:Integrable (fun x=>f x^2)):
    Integrable (fun x=>w x*f x^2):=by
  apply (I.const_mul M).mono' (W.mul (F.pow_const 2)).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖w x*f x^2‖ ≤ M*f x^2
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (f x))]
  exact mul_le_mul_of_nonneg_right (B x) (sq_nonneg _)

lemma groundMean_range(v:ℝ)(V:0 < v)(w:ℝ→ℝ)(M:ℝ)(W:Measurable w)
    (B:∀ x,0 ≤ w x ∧ w x ≤ M):0 ≤ groundMean v w ∧ groundMean v w ≤ M:=by
  have I:=bounded_sq_int w (ground v) M W (ground_cont v).measurable
    (fun x=>by rw [abs_of_nonneg (B x).1];exact (B x).2) (ground_integrable v V)
  have J:(∫x,w x*ground v x^2) ≤ M*(∫x,ground v x^2):=by
    rw [←integral_const_mul]
    apply integral_mono I ((ground_integrable v V).const_mul M)
    intro x
    exact mul_le_mul_of_nonneg_right (B x).2 (sq_nonneg _)
  unfold groundMean
  exact ⟨div_nonneg (integral_nonneg (fun x=>mul_nonneg (B x).1 (sq_nonneg _))) (ground_norm_pos v V).le,
    (div_le_iff₀ (ground_norm_pos v V)).2 J⟩

lemma abs_sq_difference(a b η:ℝ)(H:0 < η):
    |a^2-b^2| ≤ η*a^2+(1+1/η)*(a-b)^2:=by
  have E:=young_weighted (a:=2*η) (by positivity) 1 |a| |a-b| zero_le_one
  rw [sq_abs,sq_abs] at E
  have J:2*|a| *|a-b| ≤ η*a^2+(1/η)*(a-b)^2:=by
    convert E using 1 <;> field_simp [H.ne'] <;>ring
  have L:=abs_add_le (2*a*(a-b)) (-(a-b)^2)
  rw [abs_neg,abs_of_nonneg (sq_nonneg (a-b)),abs_mul,abs_mul (2:ℝ),abs_of_pos (by norm_num : 0 < (2:ℝ))] at L
  have S:a^2-b^2=2*a*(a-b)+(-(a-b)^2):=by ring
  rw [S]
  linarith only [L,J]

theorem actual_mean_stability(v:ℝ)(V:0 < v)(F:Trial)(w:ℝ→ℝ)(M η:ℝ)
    (W:Measurable w)(B:∀ x,0 ≤ w x ∧ w x ≤ M)(H:0 < η):
    trialMean F w-groundMean v w ≤
    M*(η+(1+1/η)*((∫x,(difference v F x)^2)/trialNorm F)):=by
  let m:=groundMean v w
  let c:=(F.f 0)^2
  have U:0 ≤ m ∧ m ≤ M:=groundMean_range v V w M W B
  have P:0 ≤ M:=U.1.trans U.2
  have WF:Measurable F.f:=(continuous_iff_continuousAt.mpr (fun x=>(F.jet x).continuousAt)).measurable
  have WG:Measurable (ground v):=(ground_cont v).measurable
  have W0:Measurable (fun x=>w x-m):=W.sub measurable_const
  have A:∀ x,|w x-m| ≤ M:=fun x=>abs_le.mpr ⟨by linarith [(B x).1,U.2],by linarith [(B x).2,U.1]⟩
  have I:=bounded_sq_int (fun x=>w x-m) F.f M W0 WF A F.norm_L1
  have J:=bounded_sq_int (fun x=>w x-m) (ground v) M W0 WG A (ground_integrable v V)
  have L:=bounded_sq_int w (ground v) M W WG
    (fun x=>by rw [abs_of_nonneg (B x).1];exact (B x).2) (ground_integrable v V)
  have R:=bounded_sq_int w F.f M W WF
    (fun x=>by rw [abs_of_nonneg (B x).1];exact (B x).2) F.norm_L1
  have Z:(∫x,(w x-m)*ground v x^2)=0:=by
    simp_rw [sub_mul]
    rw [integral_sub L ((ground_integrable v V).const_mul m),integral_const_mul]
    dsimp [m,groundMean]
    rw [div_mul_cancel₀ _ (ground_norm_pos v V).ne',sub_self]
  have E1:Integrable (fun x=>(w x-m)*F.f x^2-c*((w x-m)*ground v x^2)):=I.sub (J.const_mul c)
  have E2:Integrable (fun x=>M*(η*F.f x^2+(1+1/η)*(difference v F x)^2)):=
    ((F.norm_L1.const_mul η).add ((difference_L1 v V F).const_mul _)).const_mul M
  have E:=integral_mono E1 E2 (fun x=>by
    change (w x-m)*F.f x^2-c*((w x-m)*ground v x^2) ≤ M*(η*F.f x^2+(1+1/η)*(difference v F x)^2)
    have T: (w x-m)*F.f x^2-c*((w x-m)*ground v x^2)=(w x-m)*(F.f x^2-(F.f 0*ground v x)^2):=by dsimp [c];ring
    rw [T]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    have S:=mul_le_mul_of_nonneg_right (A x) (abs_nonneg (F.f x^2-(F.f 0*ground v x)^2))
    exact S.trans (mul_le_mul_of_nonneg_left (abs_sq_difference _ _ η H) P))
  rw [integral_sub I (J.const_mul c),integral_const_mul,Z,mul_zero,sub_zero,integral_const_mul,
    integral_add (F.norm_L1.const_mul η) ((difference_L1 v V F).const_mul _),
    integral_const_mul,integral_const_mul] at E
  have E':(∫x,(w x-m)*F.f x^2)=(∫x,w x*F.f x^2)-m*trialNorm F:=by
    simp_rw [sub_mul]
    rw [integral_sub R (F.norm_L1.const_mul m),integral_const_mul] <;> rfl
  rw [E'] at E
  change (∫x,w x*F.f x^2)-m*trialNorm F ≤ M*(η*trialNorm F+(1+1/η)*(∫x,(difference v F x)^2)) at E
  have N:0 < trialNorm F:=F.norm_pos
  change trialMean F w-m ≤ _
  unfold trialMean
  -- Both sides divide by the exact positive original trial norm.
  have E3:=div_le_div_of_nonneg_right E N.le
  rw [show ((∫x,w x*F.f x^2)-m*trialNorm F)/trialNorm F=(∫x,w x*F.f x^2)/trialNorm F-m by field_simp [N.ne'],
      show (M*(η*trialNorm F+(1+1/η)*(∫x,(difference v F x)^2)))/trialNorm F=
        M*(η+(1+1/η)*((∫x,(difference v F x)^2)/trialNorm F)) by field_simp [N.ne'] <;>ring] at E3
  exact E3

#print axioms actual_mean_stability
end AdS5CFT4.Localization.LadderFinite
