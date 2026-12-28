import AdS5CFT4.Gauge.CompactRealTests

/-! # Classical improved stress tensor and the four-dimensional trace Ward identity

Euclidean flat space, ordinary fundamental colour trace; B=−iA, Y=−iX.
We clear the factor 12 in the tensor: the physical Euclidean convention is
−1/(12g²) times `improved12`. Thus the curvature-square coefficient is 1/4
and the scalar improvement is 1/6. The trace identity is off shell; it
becomes traceless on the scalar Euler equations alone. It is not a quantum
Weyl-anomaly or quantum central-charge theorem. -/
namespace AdS5CFT4.Gauge
open scoped BigOperators
variable {R : Type*} [CommRing R] {N : ℕ}

def rawSquare (p : Chart R) (C : Bosons N R) :=
  ∑ i, ∑ j, pair (tensor p C i j) (tensor p C i j)
def gaugeSquare (p : Chart R) (B : Connection N R) :=
  ∑ μ, ∑ ν, pair (curv p B μ ν) (curv p B μ ν)
def gradientSquare (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R) :=
  ∑ μ, ∑ I, pair (cov p B μ (Y I)) (cov p B μ (Y I))
def potentialSquare (Y : ScalarLabel → Colour N R) :=
  ∑ I, ∑ J, pair (bracket (Y I) (Y J)) (bracket (Y I) (Y J))
def scalarPair (Y : ScalarLabel → Colour N R) := ∑ I, pair (Y I) (Y I)
def laplacian (p : Chart R) (f : R) := ∑ μ, p.partialD μ (p.partialD μ f)
def delta (μ ν : Space) : R := if μ=ν then 1 else 0

private theorem weight_one : weight (fun _ : Space => (1:R)) = fun _ => 1 := by
  funext i; cases i <;> rfl

theorem rawSquare_components (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R) :
    rawSquare p (pack B Y) = gaugeSquare p B + 2*gradientSquare p B Y + potentialSquare Y := by
  simpa only [density, weight_one, mul_one, one_mul, rawSquare, gaugeSquare,
    gradientSquare, potentialSquare] using density_components p 1 (fun _ => 1) B Y

def stressRow (p : Chart R) (C : Bosons N R) (μ ν : Space) :=
  ∑ i, pair (tensor p C (.inl μ) i) (tensor p C (.inl ν) i)

theorem stressRow_trace (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R) :
    ∑ μ, stressRow p (pack B Y) μ μ = gaugeSquare p B + gradientSquare p B Y := by
  simp only [stressRow, Fintype.sum_sum_type, tensor_spacetime, tensor_mixed, Finset.sum_add_distrib,
    gaugeSquare, gradientSquare]

def improved12 (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R) (μ ν : Space) :=
  12*stressRow p (pack B Y) μ ν -
    3*(delta μ ν : R)*rawSquare p (pack B Y) +
    2*((delta μ ν : R)*laplacian p (scalarPair Y) - p.partialD μ (p.partialD ν (scalarPair Y)))

theorem improved_symmetric (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R)
    (μ ν : Space) : improved12 p B Y μ ν = improved12 p B Y ν μ := by
  have h : stressRow p (pack B Y) μ ν = stressRow p (pack B Y) ν μ := by
    apply Finset.sum_congr rfl; intro i _; exact pair_symm _ _
  unfold improved12
  rw [h, p.commute' μ ν]
  by_cases he : μ=ν <;> simp [delta, he, Ne.symm]

def scalarAcceleration (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R) :=
  ∑ μ, ∑ I, pair (Y I) (cov p B μ (cov p B μ (Y I)))

private theorem product_square_lap_term (p : Chart R) (B : Connection N R) (μ : Space)
    (X : Colour N R) : p.partialD μ (p.partialD μ (pair X X)) =
    2*(pair (cov p B μ X) (cov p B μ X) + pair X (cov p B μ (cov p B μ X))) := by
  have rule (U V : Colour N R) : p.partialD μ (pair U V) =
      pair (cov p B μ U) V + pair U (cov p B μ V) :=
    trace_product_rule p (pack B (fun _ => 0)) (.inl μ) U V
  rw [rule X X, pair_symm (cov p B μ X) X, map_add, rule]
  ring

theorem laplacian_scalar_pair (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R) :
    laplacian p (scalarPair Y) = 2*(gradientSquare p B Y + scalarAcceleration p B Y) := by
  simp only [laplacian, scalarPair, map_sum, product_square_lap_term p B, gradientSquare,
    scalarAcceleration, mul_add, Finset.mul_sum, Finset.sum_add_distrib]

private theorem euler_pair_term (U V : Colour N R) :
    pair U (bracket V (bracket V U)) = -pair (bracket V U) (bracket V U) := by
  have h := pair_bracket_invariant V U (bracket V U)
  rw [eq_neg_iff_add_eq_zero]; simpa only [add_comm] using h

private theorem pair_sum_right {ι : Type*} [Fintype ι] (X : Colour N R) (Y : ι → Colour N R) :
    pair X (∑ i, Y i) = ∑ i, pair X (Y i) := by
  simp [pair, Finset.mul_sum, Matrix.trace_sum]

theorem scalar_euler_contraction (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R) :
    (∑ I, pair (Y I) (euler p (weight (fun _ => 1)) (pack B Y) (.inr I))) =
      scalarAcceleration p B Y - potentialSquare Y := by
  simp only [euler_scalar, one_smul, pair_add_right, pair_sum_right, Finset.sum_add_distrib,
    euler_pair_term, Finset.sum_neg_distrib, scalarAcceleration, potentialSquare]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ScalarLabel)) (t := (Finset.univ : Finset Space)),
    Finset.sum_comm (f := fun I J : ScalarLabel => pair (bracket (Y J) (Y I)) (bracket (Y J) (Y I)))]
  abel

/-- The normalized classical trace equals precisely the contraction of the scalar
Euler expressions; the gauge Euler equation and gauge fixing are not used. -/
theorem improved_trace_identity (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R) :
    ∑ μ, improved12 p B Y μ μ =
      12 * ∑ I, pair (Y I) (euler p (weight (fun _ => 1)) (pack B Y) (.inr I)) := by
  simp only [improved12, delta, ↓reduceIte, mul_one, one_mul, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← Finset.mul_sum, ← Finset.mul_sum, stressRow_trace]
  change _ - _ + (_ - 2*laplacian p (scalarPair Y)) = _
  rw [scalar_euler_contraction, rawSquare_components, laplacian_scalar_pair p B]
  ring

theorem classical_trace_ward (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R)
    (he : ∀ I, euler p (weight (fun _ => 1)) (pack B Y) (.inr I) = 0) :
    ∑ μ, improved12 p B Y μ μ = 0 := by
  rw [improved_trace_identity]; simp [he, pair]

#print axioms improved_trace_identity
#print axioms classical_trace_ward
end AdS5CFT4.Gauge
