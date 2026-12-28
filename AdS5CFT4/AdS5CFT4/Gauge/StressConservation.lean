import AdS5CFT4.Gauge.StressTrace

/-! # Local translation Ward identity for the improved four-dimensional stress

The contracted nonabelian Bianchi identity cancels the derivative of the
quartic trace action, and the improvement has identically zero divergence.
The remaining term is exactly Σ_j Tr(E_j H_{νj}), including the six scalar
Euler components. None of the equations of motion is used off shell. -/
namespace AdS5CFT4.Gauge
open scoped BigOperators
variable {R : Type*} [CommRing R] {N : ℕ}

theorem coupled_bianchi (p : Chart R) (C : Bosons N R) (i j k : Label) :
    coupled p C i (tensor p C j k) + coupled p C j (tensor p C k i) +
      coupled p C k (tensor p C i j) = 0 := by
  simp only [coupled, tensor, bracket, map_add, map_sub, slotD_mul, slotD_comm p i j,
    slotD_comm p i k, slotD_comm p j k]
  noncomm_ring

private theorem bianchi_transfer (p : Chart R) (C : Bosons N R) (i n j : Label) :
    coupled p C i (tensor p C n j) =
      coupled p C n (tensor p C i j) + coupled p C j (tensor p C n i) := by
  have h := coupled_bianchi p C i n j
  rw [tensor_skew p C i j, tensor_skew p C n i, coupled_neg, coupled_neg] at h
  rw [← sub_eq_zero]; convert h using 1; abel

private def qTerm (p : Chart R) (C : Bosons N R) (n : Label) :=
  ∑ i, ∑ j, pair (tensor p C i j) (coupled p C i (tensor p C n j))

private theorem raw_derivative (p : Chart R) (C : Bosons N R) (n : Label) :
    baseD p n (rawSquare p C) = 4*qTerm p C n := by
  let H := tensor p C
  let D := coupled p C
  let S := ∑ i, ∑ j, pair (H i j) (D n (H i j))
  let Q := qTerm p C n
  have swap : (∑ i, ∑ j, pair (H i j) (D j (H n i))) = -Q := by
    rw [Finset.sum_comm]
    simp only [Q, qTerm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    change pair (tensor p C j i) _ = _
    rw [tensor_skew p C i j, pair_neg_left]
  have bs : Q = S + (-Q) := by
    calc Q = ∑ i, ∑ j, (pair (H i j) (D n (H i j)) + pair (H i j) (D j (H n i))) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          exact congrArg (pair (H i j)) (bianchi_transfer p C i n j) |>.trans
            (pair_add_right _ _ _)
         _ = S + (-Q) := by simp only [Finset.sum_add_distrib, swap, S]
  have step : baseD p n (rawSquare p C) = S + S := by
    simp only [rawSquare, map_sum, trace_product_rule p C, Finset.sum_add_distrib]
    have sym (i j) : pair (D n (H i j)) (H i j) = pair (H i j) (D n (H i j)) := pair_symm _ _
    change (∑ i, ∑ j, pair (D n (H i j)) (H i j)) + S = S+S
    simp only [sym, S]
  have sq : S=Q+Q := by
    calc S = (S + -Q) + Q := by abel
         _ = Q+Q := by rw [← bs]
  rw [step,sq]; change Q+Q+(Q+Q) = 4*Q; ring

private theorem row_divergence (p : Chart R) (C : Bosons N R) (ν : Space) :
    (∑ μ, p.partialD μ (stressRow p C μ ν)) =
    (∑ j, pair (euler p (fun _ => 1) C j) (tensor p C (.inl ν) j)) + qTerm p C (.inl ν) := by
  let K (i : Label) := ∑ j, pair (tensor p C i j) (tensor p C (.inl ν) j)
  have sp : (∑ μ, p.partialD μ (stressRow p C μ ν)) = ∑ i, baseD p i (K i) := by
    rw [Fintype.sum_sum_type]; simp [baseD, K, stressRow]
  rw [sp]
  simp only [K, map_sum, trace_product_rule p C, Finset.sum_add_distrib, qTerm, euler, one_smul]
  simp only [pair, Finset.sum_mul, Matrix.trace_sum]
  congr 1
  rw [Finset.sum_comm]

private theorem d_const_mul_nat (p : Chart R) (μ : Space) (n : ℕ) (f : R) :
    p.partialD μ ((n:R)*f) = (n:R)*p.partialD μ f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

private theorem improved_divergence_part (p : Chart R) (ν : Space) (f : R) :
    ∑ μ, p.partialD μ ((delta μ ν : R) * laplacian p f - p.partialD μ (p.partialD ν f)) = 0 := by
  have h (μ : Space) : p.partialD μ (p.partialD μ (p.partialD ν f)) =
      p.partialD ν (p.partialD μ (p.partialD μ f)) := by
    rw [p.commute' μ ν f, p.commute' μ ν]
  simp only [map_sub, Finset.sum_sub_distrib, h]
  have kd (μ : Space) : p.partialD μ ((delta μ ν : R)*laplacian p f) =
      if μ=ν then p.partialD ν (laplacian p f) else 0 := by
    by_cases e : μ=ν <;> simp [delta,e]
  simp only [kd, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [laplacian, map_sum, sub_self]

/-- Complete local conservation law with explicit force from the Euler operators.
The sign convention matches `improved12`; there is no quantum statement here. -/
theorem improved_divergence_identity (p : Chart R) (B : Connection N R)
    (Y : ScalarLabel → Colour N R) (ν : Space) :
    ∑ μ, p.partialD μ (improved12 p B Y μ ν) =
      12 * ∑ j, pair (euler p (fun _ => 1) (pack B Y) j) (tensor p (pack B Y) (.inl ν) j) := by
  let C := pack B Y
  have kd (μ : Space) : p.partialD μ (3*(delta μ ν : R)*rawSquare p C) =
      if μ=ν then 3*p.partialD ν (rawSquare p C) else 0 := by
    by_cases e : μ=ν
    · subst ν; simp only [delta, ↓reduceIte, mul_one]
      exact d_const_mul_nat p μ 3 _
    · simp [delta,e]
  have dr : p.partialD ν (rawSquare p C) = 4*qTerm p C (.inl ν) := raw_derivative p C (.inl ν)
  change (∑ μ, p.partialD μ (12*stressRow p C μ ν - 3*(delta μ ν : R)*rawSquare p C +
      2*((delta μ ν : R)*laplacian p (scalarPair Y)-p.partialD μ (p.partialD ν (scalarPair Y))))) = _
  have d12 (μ : Space) (f : R) : p.partialD μ (12*f) = 12*p.partialD μ f := d_const_mul_nat p μ 12 f
  have d2 (μ : Space) (f : R) : p.partialD μ (2*f) = 2*p.partialD μ f := d_const_mul_nat p μ 2 f
  simp only [map_add,map_sub,kd,d12,d2,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,← Finset.mul_sum]
  have imp := improved_divergence_part p ν (scalarPair Y)
  simp only [map_sub,Finset.sum_sub_distrib] at imp
  rw [row_divergence,dr,imp]; ring

theorem classical_translation_ward (p : Chart R) (B : Connection N R)
    (Y : ScalarLabel → Colour N R) (he : ∀ j, euler p (fun _ => 1) (pack B Y) j = 0) (ν : Space) :
    ∑ μ, p.partialD μ (improved12 p B Y μ ν) = 0 := by
  rw [improved_divergence_identity]; simp [he,pair]

#print axioms improved_divergence_identity
#print axioms classical_translation_ward
end AdS5CFT4.Gauge
