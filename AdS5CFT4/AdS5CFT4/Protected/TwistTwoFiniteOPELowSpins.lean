import AdS5CFT4.Protected.TwistTwoFiniteOPE
/-! The first nontrivial long operators' normalized three-point
finite shift from the actual charged source, not from a supplied
formula for b_j. The protected j=0 row fixes normalization.
Independent literature comparison: Plefka–Wiegandt 1207.4784
Eq. (31) predicts the harmonic expression, checked only after
the lower triangular system is solved. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Finset
open AdS5CFT4.SUSY.PositiveBlock (step)

lemma choose4 : Nat.choose 4 2=6:=by decide
lemma choose8 : Nat.choose 8 4=70:=by decide
lemma choose12 : Nat.choose 12 6=924:=by decide

set_option maxHeartbeats 1000000 in
lemma finite_rows (b:ℕ→ℝ):
 finiteRow b 0=4*b 0 ∧
 finiteRow b 2=4*b 0/3+2*b 1/3 ∧
 finiteRow b 4=4*b 0/5+8*b 1/7+2*b 2/35+46/49 ∧
 finiteRow b 6=4*b 0/7+25*b 1/21+18*b 2/77+b 3/231+689575/426888:=by
 norm_num [finiteRow,treeA,block,AdS5CFT4.SUSY.PositiveBlock.coeff,step,
   harmonic1,weightDerivative,coeffLog,stepLog,sum_range_succ,choose4,choose8,choose12]
 all_goals ring_nf <;> simp

lemma measured_rows:
 measuredFinite 0=0 ∧ measuredFinite 2= -2 ∧ measuredFinite 4= -49/18 ∧
 measuredFinite 6= -5269/1800:=by
 norm_num [measuredFinite,sourceMoment,coeff,sum_range_succ]

set_option maxHeartbeats 1000000 in
lemma tree_log_rows:
 treeRow 0=2∧treeRow 2=1∧treeRow 4=1∧treeRow 6=1∧
 logRow 0=measuredLog 0∧logRow 2=measuredLog 2∧
 logRow 4=measuredLog 4∧logRow 6=measuredLog 6:=by
 norm_num [treeRow,logRow,treeA,block,AdS5CFT4.SUSY.PositiveBlock.coeff,step,
   harmonic1,measuredLog,sourceMoment,coeff,sum_range_succ,choose4,choose8,choose12]

theorem measured_spin0123 (b:ℕ→ℝ)
 (H:∀m,finiteRow b (2*m)=measuredFinite (2*m)):
 b 0=0 ∧ b 1= -3 ∧ b 2= -1025/252 ∧ b 3= -3871/825:=by
 obtain ⟨A,B,C,D⟩:=finite_rows b
 obtain ⟨a,c,d,e⟩:=measured_rows
 have h0:=H 0;norm_num at h0
 rw [A,a] at h0
 have h2:=H 1;norm_num at h2
 rw [B,c] at h2
 have h4:=H 2;norm_num at h4
 rw [C,d] at h4
 have h6:=H 3;norm_num at h6
 rw [D,e] at h6
 exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem comparison_prediction (b:ℕ→ℝ)
 (H:∀m,finiteRow b (2*m)=measuredFinite (2*m)):
 b 0=predictedRatio 0 ∧ b 1=predictedRatio 2 ∧ b 2=predictedRatio 4 ∧ b 3=predictedRatio 6:=by
 obtain ⟨A,B,C,D⟩:=measured_spin0123 b H
 rw [A,B,C,D]
 norm_num [predictedRatio,harmonic1,harmonic2,sum_range_succ]

#print axioms finite_rows
#print axioms tree_log_rows
#print axioms measured_spin0123
#print axioms comparison_prediction
end AdS5CFT4.Protected.HighSpin.FiniteOPE
