import AdS5CFT4.Gauge.ReducedBosons

/-! # Exact first variation and the bosonic field equations

We compare the literal trace density at C+t a and at C. The coefficient linear
in the spacetime-constant parameter t is split into total divergence and bulk
equations. The remainder is exhibited, not assumed differentiable or dropped. -/
namespace AdS5CFT4.Gauge

open scoped BigOperators
variable {R : Type*} [CommRing R] {N : ℕ}

theorem pair_add_left (X Y Z : Colour N R) : pair (X+Y) Z = pair X Z + pair Y Z := by
  simp [pair, add_mul, Matrix.trace_add]
theorem pair_add_right (X Y Z : Colour N R) : pair X (Y+Z) = pair X Y + pair X Z := by
  simp [pair, mul_add, Matrix.trace_add]
theorem pair_sub_right (X Y Z : Colour N R) : pair X (Y-Z) = pair X Y - pair X Z := by
  simp [pair, mul_sub, Matrix.trace_sub]
theorem pair_neg_left (X Y : Colour N R) : pair (-X) Y = -(pair X Y) := by simp [pair]
theorem pair_smul_left (c : R) (X Y : Colour N R) : pair (c • X) Y = c * pair X Y := by
  simp [pair, Matrix.trace_smul]
theorem pair_smul_right (c : R) (X Y : Colour N R) : pair X (c • Y) = c * pair X Y := by
  simp [pair, Matrix.trace_smul]

theorem slotD_smul_const (p : Chart R) (t : R) (ht : ∀ μ, p.partialD μ t = 0)
    (i : Label) (X : Colour N R) : slotD p i (t • X) = t • slotD p i X := by
  cases i with
  | inl μ =>
    ext a b
    change p.partialD μ (t * X a b) = t * p.partialD μ (X a b)
    simp [p.leibniz, ht]
  | inr I => simp [slotD]

def shift (C a : Bosons N R) (t : R) : Bosons N R := fun i => C i + t • a i

def tangentTensor (p : Chart R) (C a : Bosons N R) (i j : Label) :=
  coupled p C i (a j) - coupled p C j (a i)

theorem tensor_shift (p : Chart R) (C a : Bosons N R) (t : R) (ht : ∀ μ, p.partialD μ t = 0)
    (i j : Label) : tensor p (shift C a t) i j = tensor p C i j +
      t • (tangentTensor p C a i j + t • bracket (a i) (a j)) := by
  simp only [tensor, shift, tangentTensor, coupled, bracket, map_add, slotD_smul_const p t ht,
    add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]
  abel

def firstDensity (p : Chart R) (k : R) (w : Label → R) (C a : Bosons N R) :=
  2*k * ∑ i, ∑ j, w i * w j * pair (tensor p C i j) (tangentTensor p C a i j)

private theorem pair_shift (H K Q : Colour N R) (t : R) :
    pair (H + t • (K+t • Q)) (H + t • (K+t • Q)) =
    pair H H + t*(2*pair H K) + t^2*(2*pair H Q + pair (K+t • Q) (K+t • Q)) := by
  simp only [pair_add_left, pair_add_right, pair_smul_left, pair_smul_right]
  rw [pair_symm K H, pair_symm Q H, pair_symm Q K]
  ring

/-- Nonperturbative polynomial identity; in particular this is the first variation,
not merely a formal declaration of the linearized action. -/
theorem density_shift (p : Chart R) (k : R) (w : Label → R) (C a : Bosons N R)
    (t : R) (ht : ∀ μ, p.partialD μ t = 0) :
    density p k w (shift C a t) = density p k w C + t * firstDensity p k w C a +
      t^2 * (k * ∑ i, ∑ j, w i * w j * (
        2 * pair (tensor p C i j) (bracket (a i) (a j)) +
          pair (tangentTensor p C a i j + t • bracket (a i) (a j))
               (tangentTensor p C a i j + t • bracket (a i) (a j)))) := by
  simp only [density, firstDensity, tensor_shift p C a t ht, pair_shift]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  ring

/-- Matrix Euler expression with free lower slot j; w_j is included in the final pairing. -/
def euler (p : Chart R) (w : Label → R) (C : Bosons N R) (j : Label) : Colour N R :=
  ∑ i, w i • coupled p C i (tensor p C i j)

def boundary (p : Chart R) (k : R) (w : Label → R) (C a : Bosons N R) :=
  4*k * ∑ i, ∑ j, w i * w j * baseD p i (pair (tensor p C i j) (a j))

def bulk (p : Chart R) (k : R) (w : Label → R) (C a : Bosons N R) :=
  4*k * ∑ j, w j * pair (euler p w C j) (a j)

/-- Off-shell first variation: boundary contribution minus Euler pairing. -/
theorem first_variation (p : Chart R) (k : R) (w : Label → R) (C a : Bosons N R) :
    firstDensity p k w C a = boundary p k w C a - bulk p k w C a := by
  let term := fun i j => w i * w j * pair (tensor p C i j) (coupled p C i (a j))
  have swap : (∑ i, ∑ j, w i*w j * pair (tensor p C i j) (coupled p C j (a i))) =
      -(∑ i, ∑ j, term i j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [tensor_skew p C i j, pair_neg_left]
    dsimp [term]; ring
  have f : firstDensity p k w C a = 4*k * ∑ i, ∑ j, term i j := by
    simp only [firstDensity, tangentTensor, pair_sub_right, mul_sub, Finset.sum_sub_distrib, swap]
    dsimp [term]; ring
  have b : (∑ j, w j * pair (euler p w C j) (a j)) =
      ∑ i, ∑ j, w i*w j * pair (coupled p C i (tensor p C i j)) (a j) := by
    simp only [euler, pair, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [f, boundary, bulk, b, ← mul_sub]
  congr 1
  simp only [trace_product_rule p C, mul_add, Finset.sum_add_distrib]
  dsimp [term]
  ring

/-- In the gauge equation, six scalar currents source the Yang–Mills divergence. -/
theorem euler_gauge (p : Chart R) (w : Space → R) (B : Connection N R)
    (Y : ScalarLabel → Colour N R) (ν : Space) :
    euler p (weight w) (pack B Y) (.inl ν) =
      (∑ μ, w μ • cov p B μ (curv p B μ ν)) - ∑ I, bracket (Y I) (cov p B ν (Y I)) := by
  simp only [euler, Fintype.sum_sum_type, weight, Sum.elim_inl, Sum.elim_inr, tensor_spacetime,
    coupled_spacetime, coupled_internal, one_smul]
  have h (I : ScalarLabel) : tensor p (pack B Y) (.inr I) (.inl ν) = -cov p B ν (Y I) := by
    rw [tensor_skew, tensor_mixed]
  simp only [h, bracket, mul_neg, neg_mul, ← Finset.sum_neg_distrib, sub_eq_add_neg, neg_neg,
    neg_add_rev]
  congr 1
  apply Finset.sum_congr rfl; intro I _; abel

theorem euler_scalar (p : Chart R) (w : Space → R) (B : Connection N R)
    (Y : ScalarLabel → Colour N R) (I : ScalarLabel) :
    euler p (weight w) (pack B Y) (.inr I) =
      (∑ μ, w μ • cov p B μ (cov p B μ (Y I))) + ∑ J, bracket (Y J) (bracket (Y J) (Y I)) := by
  simp [euler, Fintype.sum_sum_type, weight]

#print axioms density_shift
#print axioms first_variation
#print axioms euler_gauge
#print axioms euler_scalar
end AdS5CFT4.Gauge
