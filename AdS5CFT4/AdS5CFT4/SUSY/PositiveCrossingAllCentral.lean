import AdS5CFT4.SUSY.PositiveCrossingGap

/-! The same actual two-point crossing functional, now with
a uniform certified margin on the entire physical range
q=1/c in [0,4/3]. Endpoint polynomial evaluations are
algebraic estimates, not claims about source applicability
at either q=0 or c=3/4. BRR Eq.2.31 applies for c>3/4. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Finset

private lemma certified_log16 {x A B:ℝ}(h0:0≤x)(h1:x<1)
    (L:A≤2*(∑i∈range 16,x^(2*i+1)/(2*i+1)))
    (U:2*((∑i∈range 16,x^(2*i+1)/(2*i+1))+x^(2*16+1)/(1-x^2))≤B):
    A≤log ((1+x)/(1-x)) ∧ log ((1+x)/(1-x))≤B:=by
  have P:=sum_range_le_log_div h0 h1 16
  have Q:=log_div_le_sum_range_add h0 h1 16
  exact ⟨by linarith,by linarith⟩

lemma log_two_thirds_precise: -40546512/100000000≤log (2/3:ℝ) ∧ log (2/3:ℝ)≤ -40546510/100000000:=by
  have J:=certified_log16 (x:=1/5) (A:=40546510/100000000) (B:=40546512/100000000)
    (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  rw [show (1+(1/5:ℝ))/(1-1/5)=3/2 by norm_num] at J
  rw [show (2/3:ℝ)=(3/2)⁻¹ by norm_num,Real.log_inv]
  constructor <;>linarith [J.1,J.2]

lemma log_one_third_precise: -109861230/100000000≤log (1/3:ℝ) ∧ log (1/3:ℝ)≤ -109861228/100000000:=by
  have J:=certified_log16 (x:=1/2) (A:=109861228/100000000) (B:=109861230/100000000)
    (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  rw [show (1+(1/2:ℝ))/(1-1/2)=3 by norm_num] at J
  rw [one_div,Real.log_inv]
  constructor <;>linarith [J.1,J.2]

lemma log_three_fifths_precise: -51082563/100000000≤log (3/5:ℝ) ∧ log (3/5:ℝ)≤ -51082561/100000000:=by
  have J:=certified_log16 (x:=1/4) (A:=51082561/100000000) (B:=51082563/100000000)
    (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  rw [show (1+(1/4:ℝ))/(1-1/4)=5/3 by norm_num] at J
  rw [show (3/5:ℝ)=(5/3)⁻¹ by norm_num,Real.log_inv]
  constructor <;>linarith [J.1,J.2]

lemma log_two_fifths_precise: -91629074/100000000≤log (2/5:ℝ) ∧ log (2/5:ℝ)≤ -91629072/100000000:=by
  have J:=certified_log16 (x:=3/7) (A:=91629072/100000000) (B:=91629074/100000000)
    (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  rw [show (1+(3/7:ℝ))/(1-3/7)=5/2 by norm_num] at J
  rw [show (2/5:ℝ)=(5/2)⁻¹ by norm_num,Real.log_inv]
  constructor <;>linarith [J.1,J.2]

private lemma square_bounds {x l h:ℝ}(L:l≤x)(H:x≤h)(N:h≤0):h^2≤x^2 ∧ x^2≤l^2:=by
  constructor
  · have E:=mul_nonneg (sub_nonneg.mpr H) (show -(h+x)≥0 by linarith)
    nlinarith
  · have E:=mul_nonneg (sub_nonneg.mpr L) (show -(x+l)≥0 by linarith)
    nlinarith

def S1q(q:ℝ):ℝ:=(81*shortDiag q (2/5)-16*shortDiag q (3/5))/625-13/125-q/5
def S2q(q:ℝ):ℝ:=(16*shortDiag q (1/3)-shortDiag q (2/3))/81-5/27-q/3
def gapFactor:ℝ:=(8000/2511)*(169/200)^11
def margin(q:ℝ):ℝ:=S1q q-gapFactor*S2q q

lemma actual_sources_q(c:ℝ):S1 c=S1q c⁻¹ ∧ S2 c=S2q c⁻¹:=by
  constructor
  · unfold S1 S1q
    ring
  · unfold S2 S2q shortSource
    ring

lemma margin_affine(q:ℝ):margin q=(1-3*q/4)*margin 0+(3*q/4)*margin (4/3):=by
  unfold margin S1q S2q
  simp_rw [short_at_third,short_at_twothirds,short_at_twofifths,short_at_threefifths]
  ring

lemma margin_at_zero:0<margin 0:=by
  have A:=log_two_thirds_precise
  have B:=log_one_third_precise
  have D:=log_three_fifths_precise
  have E:=log_two_fifths_precise
  have A2:=square_bounds A.1 A.2 (by norm_num)
  have B2:=square_bounds B.1 B.2 (by norm_num)
  have D2:=square_bounds D.1 D.2 (by norm_num)
  have E2:=square_bounds E.1 E.2 (by norm_num)
  unfold margin S1q S2q gapFactor
  rw [short_at_third,short_at_twothirds,short_at_twofifths,short_at_threefifths]
  norm_num at A B D E A2 B2 D2 E2 ⊢
  linarith [A.1,A.2,B.1,B.2,D.1,D.2,E.1,E.2,A2.1,A2.2,B2.1,B2.2,
    D2.1,D2.2,E2.1,E2.2]

lemma margin_at_fourthirds:0<margin (4/3):=by
  have A:=log_two_thirds_precise
  have B:=log_one_third_precise
  have D:=log_three_fifths_precise
  have E:=log_two_fifths_precise
  have A2:=square_bounds A.1 A.2 (by norm_num)
  have B2:=square_bounds B.1 B.2 (by norm_num)
  have D2:=square_bounds D.1 D.2 (by norm_num)
  have E2:=square_bounds E.1 E.2 (by norm_num)
  unfold margin S1q S2q gapFactor
  rw [short_at_third,short_at_twothirds,short_at_twofifths,short_at_threefifths]
  norm_num at A B D E A2 B2 D2 E2 ⊢
  linarith [A.1,A.2,B.1,B.2,D.1,D.2,E.1,E.2,A2.1,A2.2,B2.1,B2.2,
    D2.1,D2.2,E2.1,E2.2]

theorem uniform_margin {q:ℝ}(l:0≤q)(u:q≤4/3):0<margin q:=by
  rw [margin_affine]
  by_cases Q:q=0
  · subst q
    norm_num
    exact margin_at_zero
  · have H:0<3*q/4:=by linarith [lt_of_le_of_ne l (Ne.symm Q)]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith) margin_at_zero.le)
      (mul_pos H margin_at_fourthirds)

/-- Uniform all-coupling long-gap obstruction on the physical
interacting branch c>3/4, with the actual crossing/positivity input.
No spectral truncation or assumption on the spin of the resulting state. -/
theorem all_central_long_gap {ι:Type*}(d:ι→GapDatum){c:ℝ}(hc:3/4<c)
    (left:HasSum (fun i=>weight (d i).toDatum*midKernel (d i)) (S1 c))
    (right:HasSum (fun i=>weight (d i).toDatum*kernel (d i).gLow (d i).gHigh) (S2 c)):
    ∃i,0<weight (d i).toDatum ∧ (d i).dim<7:=by
  by_contra! H
  have G(i:ι):weight (d i).toDatum=0 ∨ 7≤(d i).dim:=by
    by_cases W:weight (d i).toDatum=0
    · exact Or.inl W
    · exact Or.inr (H i (lt_of_le_of_ne (weight_nonneg _) (Ne.symm W)))
  have E:=actual_gap_sum d c left right G
  have P:0<c:=by linarith
  have M:=uniform_margin (q:=c⁻¹) (inv_nonneg.mpr P.le)
    (by rw [←one_div];apply (div_le_iff₀ P).2;linarith)
  rw [(actual_sources_q c).1,(actual_sources_q c).2] at E
  change S1q c⁻¹≤gapFactor*S2q c⁻¹ at E
  unfold margin at M
  linarith

#print axioms uniform_margin
#print axioms all_central_long_gap
end AdS5CFT4.SUSY.PositiveCrossing
