import AdS5CFT4.Perturbative.QSCHahnMomentPowerSums

/-! True uniform control of the measured positive Hahn
Jacobi coefficient relative to its large-spin quadratic
part. Bound the square and adjacent-product errors,
not just β_j∼j²/16 pointwise. This controls sums whose
number of terms grows with the physical spin. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Real Filter Finset
open scoped BigOperators Topology

def leadingBeta(j:ℕ):ℝ:=((j:ℝ)+1)^2/16

theorem beta_exact_error(j:ℕ):
    jacBeta j-leadingBeta j=(((j:ℝ)+1)^2)/(16*(4*((j:ℝ)+1)^2-1)):=by
  have Q:0≤(j:ℝ):=Nat.cast_nonneg j
  have P:0 < 4*((j:ℝ)+1)^2-1:=by nlinarith
  have A:0 < 2*(j:ℝ)+1:=by positivity
  have B:0 < 2*(j:ℝ)+3:=by positivity
  unfold jacBeta leadingBeta
  rw [show 4*((j:ℝ)+1)^2-1=(2*(j:ℝ)+1)*(2*(j:ℝ)+3) by ring]
  field_simp [P.ne',A.ne',B.ne']
  <;>ring

theorem beta_error_bound(j:ℕ):0≤jacBeta j-leadingBeta j ∧ jacBeta j-leadingBeta j≤1:=by
  have Q:0≤(j:ℝ):=Nat.cast_nonneg j
  have P:0 < 4*((j:ℝ)+1)^2-1:=by nlinarith
  rw [beta_exact_error]
  constructor
  · positivity
  · apply (div_le_iff₀ (show 0 < 16*(4*((j:ℝ)+1)^2-1) by positivity)).mpr
    nlinarith

theorem beta_sq_error_bound(j:ℕ):
    0≤jacBeta j^2-leadingBeta j^2 ∧ jacBeta j^2-leadingBeta j^2≤2*((j:ℝ)+1)^2:=by
  have A:=beta_error_bound j
  have Q:0≤(j:ℝ):=Nat.cast_nonneg j
  have L:0≤leadingBeta j:=by unfold leadingBeta;positivity
  have B:0≤jacBeta j+leadingBeta j:=by linarith [jacBeta_pos j]
  have C:jacBeta j+leadingBeta j≤2*((j:ℝ)+1)^2:=by
    have E:=A.2
    unfold leadingBeta at E ⊢
    nlinarith
  rw [show jacBeta j^2-leadingBeta j^2=(jacBeta j-leadingBeta j)*(jacBeta j+leadingBeta j) by ring]
  exact ⟨mul_nonneg A.1 B,(mul_le_mul_of_nonneg_right A.2 B).trans (by simpa using C)⟩

theorem beta_adj_error_bound(j:ℕ):
    0≤jacBeta j*jacBeta (j+1)-leadingBeta j*leadingBeta (j+1) ∧
    jacBeta j*jacBeta (j+1)-leadingBeta j*leadingBeta (j+1)≤2*((j:ℝ)+2)^2:=by
  have A:=beta_error_bound j
  have B:=beta_error_bound (j+1)
  have Q:0≤(j:ℝ):=Nat.cast_nonneg j
  have U:0≤leadingBeta j:=by unfold leadingBeta;positivity
  have V:0≤jacBeta (j+1):=(jacBeta_pos (j+1)).le
  have C:jacBeta (j+1)+leadingBeta j≤2*((j:ℝ)+2)^2:=by
    have E:=B.2
    unfold leadingBeta at E ⊢
    push_cast at E
    nlinarith
  rw [show jacBeta j*jacBeta (j+1)-leadingBeta j*leadingBeta (j+1)=
      (jacBeta j-leadingBeta j)*jacBeta (j+1)+leadingBeta j*(jacBeta (j+1)-leadingBeta (j+1)) by ring]
  exact ⟨add_nonneg (mul_nonneg A.1 V) (mul_nonneg U B.1),
    (add_le_add (mul_le_mul_of_nonneg_right A.2 V) (mul_le_mul_of_nonneg_left B.2 U)).trans (by simpa using C)⟩

#print axioms beta_error_bound
#print axioms beta_sq_error_bound
#print axioms beta_adj_error_bound
end AdS5CFT4.Perturbative.QSC.Hahn
