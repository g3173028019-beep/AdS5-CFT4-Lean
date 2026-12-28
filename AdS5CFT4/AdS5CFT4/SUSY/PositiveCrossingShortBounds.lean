import AdS5CFT4.SUSY.PositiveCrossingShortDiagonal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Certified short source at c=2 (SU(3), interacting branch).
Bounds use the actual finite artanh series and rigorous
remainder, not floating-point evaluation of cancellations. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Finset

private lemma certified_log {x A B:ℝ}(h0:0≤x)(h1:x<1)
    (L:A≤2*(∑i∈range 12,x^(2*i+1)/(2*i+1)))
    (U:2*((∑i∈range 12,x^(2*i+1)/(2*i+1))+x^(2*12+1)/(1-x^2))≤B):
    A≤log ((1+x)/(1-x)) ∧ log ((1+x)/(1-x))≤B:=by
  have P:=sum_range_le_log_div h0 h1 12
  have Q:=log_div_le_sum_range_add h0 h1 12
  exact ⟨by linarith,by linarith⟩

lemma log_two_thirds: -405466/1000000≤log (2/3:ℝ) ∧ log (2/3:ℝ)≤ -405464/1000000:=by
  have J:=certified_log (x:=1/5) (A:=405464/1000000) (B:=405466/1000000)
    (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  rw [show (1+(1/5:ℝ))/(1-1/5)=3/2 by norm_num] at J
  rw [show (2/3:ℝ)=(3/2)⁻¹ by norm_num,Real.log_inv]
  constructor <;>linarith [J.1,J.2]

lemma log_one_third: -1098613/1000000≤log (1/3:ℝ) ∧ log (1/3:ℝ)≤ -1098611/1000000:=by
  have J:=certified_log (x:=1/2) (A:=1098611/1000000) (B:=1098613/1000000)
    (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  rw [show (1+(1/2:ℝ))/(1-1/2)=3 by norm_num] at J
  rw [one_div,Real.log_inv]
  constructor <;>linarith [J.1,J.2]

lemma log_three_fifths: -510827/1000000≤log (3/5:ℝ) ∧ log (3/5:ℝ)≤ -510825/1000000:=by
  have J:=certified_log (x:=1/4) (A:=510825/1000000) (B:=510827/1000000)
    (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  rw [show (1+(1/4:ℝ))/(1-1/4)=5/3 by norm_num] at J
  rw [show (3/5:ℝ)=(5/3)⁻¹ by norm_num,Real.log_inv]
  constructor <;>linarith [J.1,J.2]

lemma log_two_fifths: -916292/1000000≤log (2/5:ℝ) ∧ log (2/5:ℝ)≤ -916290/1000000:=by
  have J:=certified_log (x:=3/7) (A:=916290/1000000) (B:=916292/1000000)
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

theorem SU3_source2: 1/24<S2 2 ∧ S2 2<49/1000:=by
  have L:=log_two_thirds
  have H:=log_one_third
  have L2:=square_bounds L.1 L.2 (by norm_num)
  have H2:=square_bounds H.1 H.2 (by norm_num)
  unfold S2 shortSource
  rw [short_at_third,short_at_twothirds]
  norm_num at L H L2 H2 ⊢
  constructor <;>linarith [L.1,L.2,H.1,H.2,L2.1,L2.2,H2.1,H2.2]

theorem SU3_source1: 1/40<S1 2 ∧ S1 2<1/36:=by
  have L:=log_three_fifths
  have H:=log_two_fifths
  have L2:=square_bounds L.1 L.2 (by norm_num)
  have H2:=square_bounds H.1 H.2 (by norm_num)
  unfold S1
  rw [short_at_twofifths,short_at_threefifths]
  norm_num at L H L2 H2 ⊢
  constructor <;>linarith [L.1,L.2,H.1,H.2,L2.1,L2.2,H2.1,H2.2]

theorem SU3_finite_coupling_OPE {ι:Type*}(d:ι→Datum)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 2)):
    (∑'j,weight (d j)*(d j).gHigh)<4:=by
  have A:=(positive_total_bound d 2 (shortDiag (2:ℝ)⁻¹ (1/3))
    (shortDiag (2:ℝ)⁻¹ (2/3)) cross).2.2
  change (∑' j,weight (d j)*(d j).gHigh)≤80*S2 2 at A
  linarith [SU3_source2.2]

#print axioms SU3_source2
#print axioms SU3_source1
#print axioms SU3_finite_coupling_OPE
end AdS5CFT4.SUSY.PositiveCrossing
