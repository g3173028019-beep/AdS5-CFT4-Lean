import AdS5CFT4.Gauge.VectorShearFixed

/-! # The shear eigenfrequency and its dispersion error

Existence and uniqueness in a small radial ball are proved by Banach's theorem.
The real decay rate is solved along with its profile. No putative limiting
dispersion relation is an assumption. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorShear
open Real Set Filter
open scoped Topology NNReal
abbrev Ball := Metric.closedBall (0:S) (1/4:ℝ)
private theorem ball_good (W : Ball) : good W.val := by
  have h := W.property
  rw [Metric.mem_closedBall,dist_eq_norm,sub_zero] at h; exact h
private instance : CompleteSpace Ball := Metric.isClosed_closedBall.completeSpace_coe
private instance : Nonempty Ball := ⟨⟨0,by simp⟩⟩
def restricted (p : ℝ) (small : |p|<1/64) (W : Ball) : Ball := ⟨iterate p W.val, by
  rw [Metric.mem_closedBall,dist_eq_norm,sub_zero]; linarith [iterate_bound p (ball_good W)]⟩
private theorem contract (p : ℝ) (small : |p|<1/64) :
    ContractingWith (1/2:ℝ≥0) (restricted p small) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro X Y
  change dist (iterate p X.val) (iterate p Y.val)≤ _*dist X.val Y.val
  rw [dist_eq_norm,dist_eq_norm]
  exact (iterate_lip p (ball_good X) (ball_good Y)).trans
    (mul_le_mul_of_nonneg_right (by norm_num; linarith) (norm_nonneg _))

def branch (p : ℝ) (small : |p|<1/64) : S := (contract p small).fixedPoint.val

theorem branch_good (p : ℝ) (small : |p|<1/64) : good (branch p small) :=
  ball_good ((contract p small).fixedPoint)
theorem branch_fixed (p : ℝ) (small : |p|<1/64) : iterate p (branch p small)=branch p small :=
  congrArg Subtype.val (contract p small).fixedPoint_isFixedPt
theorem branch_unique {p : ℝ} (small : |p|<1/64) {W : S} (h : good W) (sol : iterate p W=W) :
    W=branch p small := by
  let X : Ball := ⟨W, by simpa [good,Metric.mem_closedBall, dist_eq_norm] using h⟩
  have ss : (restricted p small) X=X := Subtype.ext sol
  exact congrArg Subtype.val ((contract p small).fixedPoint_unique ss)
theorem branch_norm {p : ℝ} (small : |p|<1/64) : ‖branch p small‖ ≤ 9*|p| := by
  rw [←branch_fixed p small]; exact iterate_bound p (branch_good p small)

def rate (p : ℝ) (small : |p|<1/64) := eig p (branch p small)
private theorem num_diff (W : S) : |num W-1/4|≤‖W‖ := by
  rw [num,←M_one,←M_sub]; exact (Mbound _ _).trans (Q_one_diff W)
private theorem denom_diff (W : S) : |denom W-1|≤‖W‖ := by
  simpa [denom] using Mbound 3 W

/-- Uniform quantitative hydrodynamic dispersion at nonzero actual momentum. -/
theorem rate_error {p : ℝ} (small : |p|<1/64) : |rate p small+p/4|≤18*p^2 := by
  let W := branch p small
  have hd := denom_lo (branch_good p small)
  change 3/4≤denom W at hd
  have pos : 0<denom W := by linarith
  have n := num_diff W; have d := denom_diff W
  have a : |num W/denom W-1/4|≤2*‖W‖ := by
    rw [show num W/denom W-1/4=((num W-1/4)-(denom W-1)/4)/denom W by
      field_simp [pos.ne']; ring,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    have s := abs_sub_le (num W-1/4) (0:ℝ) ((denom W-1)/4)
    simp only [sub_zero,zero_sub,abs_neg,abs_div] at s
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<4)] at s
    calc
      _ ≤ (5/4)*‖W‖ := by linarith only [s,n,d]
      _ ≤ (2*denom W)*‖W‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = _ := by ring
  change |-(p)*(num W/denom W)+p/4|≤18*p^2
  rw [show -(p)*(num W/denom W)+p/4=-p*(num W/denom W-1/4) by ring,abs_mul,abs_neg]
  have u := mul_le_mul_of_nonneg_left a (abs_nonneg p)
  have bb := mul_le_mul_of_nonneg_left (branch_norm small) (abs_nonneg p)
  change |p| *‖W‖≤_ at bb
  nlinarith [sq_abs p]

theorem rate_strictly_decaying {p : ℝ} (hp : 0<p) (small : |p|<1/64) : rate p small < 0 := by
  have n := abs_le.mp (num_diff (branch p small))
  have b := branch_norm small
  have pos : 0 < num (branch p small) := by linarith
  have d : 0<denom (branch p small) := by linarith [denom_lo (branch_good p small)]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (div_pos pos d)

#print axioms branch_unique
#print axioms rate_error
#print axioms rate_strictly_decaying
end AdS5CFT4.Gauge.VectorShear
