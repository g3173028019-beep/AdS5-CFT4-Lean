import AdS5CFT4.Gauge.Variation

/-! # Local gauge Noether identity and a boundary variational principle

In addition to the gauge current supplied by the six scalars, gauge invariance
forces a differential identity between their Euler equations and the covariant
divergence of the gauge equation. This is an identity off shell. The integral
corollary assumes vanishing boundary flux for the specific variation; it does
not postulate a path integral, global solution, or a converse fundamental lemma. -/
namespace AdS5CFT4.Gauge

open scoped BigOperators
variable {R : Type*} [CommRing R] {N : ℕ}

theorem slotD_mul (p : Chart R) (i : Label) (X Y : Colour N R) :
    slotD p i (X*Y) = slotD p i X * Y + X * slotD p i Y := by
  cases i with
  | inl μ => exact d_mul p μ X Y
  | inr I => simp [slotD]

theorem slotD_comm (p : Chart R) (i j : Label) (X : Colour N R) :
    slotD p i (slotD p j X) = slotD p j (slotD p i X) := by
  cases i <;> cases j <;> simp [slotD, d_comm p]

def coupledAdd (p : Chart R) (C : Bosons N R) (i : Label) : Colour N R →+ Colour N R where
  toFun := coupled p C i
  map_zero' := by simp [coupled, bracket]
  map_add' X Y := by simp only [coupled, bracket, map_add, mul_add, add_mul]; abel

theorem coupled_neg (p : Chart R) (C : Bosons N R) (i : Label) (X : Colour N R) :
    coupled p C i (-X) = -coupled p C i X := map_neg (coupledAdd p C i) X

theorem coupled_smul_const (p : Chart R) (C : Bosons N R) (i : Label) (c : R)
    (hc : ∀ μ, p.partialD μ c = 0) (X : Colour N R) :
    coupled p C i (c • X) = c • coupled p C i X := by
  simp only [coupled, bracket, slotD_smul_const p c hc, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, smul_add]

theorem coupled_sum (p : Chart R) (C : Bosons N R) (i : Label) (f : Label → Colour N R) :
    coupled p C i (∑ j, f j) = ∑ j, coupled p C i (f j) :=
  map_sum (coupledAdd p C i) f Finset.univ

theorem coupled_commutator (p : Chart R) (C : Bosons N R) (i j : Label) (X : Colour N R) :
    coupled p C i (coupled p C j X) - coupled p C j (coupled p C i X) =
      bracket (tensor p C i j) X := by
  simp only [coupled, tensor, bracket, map_add, map_sub, slotD_mul, slotD_comm p i j]
  noncomm_ring

private theorem euler_pair_flip (p : Chart R) (C : Bosons N R) (i j : Label) :
    coupled p C j (coupled p C i (tensor p C i j)) =
      -coupled p C i (coupled p C j (tensor p C j i)) := by
  have h := coupled_commutator p C i j (tensor p C i j)
  simp only [bracket, sub_self, sub_eq_zero] at h
  rw [tensor_skew p C i j, coupled_neg, coupled_neg, neg_neg, h]

/-- Let 2 be a unit in the base (in particular in every physical real/complex
coordinate algebra). The factor two is needed only by this symmetrization argument.
The signature metric can be Euclidean or Lorentzian, provided it is constant. -/
theorem noether_identity (p : Chart R) (w : Label → R) (C : Bosons N R)
    (hw : ∀ μ i, p.partialD μ (w i) = 0) (half : R) (hhalf : half+half=1) :
    ∑ j, w j • coupled p C j (euler p w C j) = 0 := by
  let T : Label → Label → Colour N R := fun j i =>
    (w j * w i) • coupled p C j (coupled p C i (tensor p C i j))
  have e : (∑ j, w j • coupled p C j (euler p w C j)) = ∑ j, ∑ i, T j i := by
    simp only [euler, coupled_sum, coupled_smul_const _ _ _ _ (fun μ => hw μ _),
      Finset.smul_sum, smul_smul, T]
  have s : (∑ j, ∑ i, T j i) = -(∑ j, ∑ i, T j i) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp [T]; rw [euler_pair_flip p C i j, smul_neg, mul_comm (w j) (w i)]
  have z := (eq_neg_iff_add_eq_zero.mp s)
  rw [e]
  calc
    (∑ j, ∑ i, T j i) = (half+half) • (∑ j, ∑ i, T j i) := by rw [hhalf, one_smul]
    _ = half • ((∑ j, ∑ i, T j i) + (∑ j, ∑ i, T j i)) := by rw [add_smul, smul_add]
    _ = 0 := by rw [z, smul_zero]

/-- In spacetime notation the divergence of the gauge Euler expression is cancelled
by the colour commutator of each scalar with its own Euler expression. -/
theorem noether_components (p : Chart R) (w : Space → R) (B : Connection N R)
    (Y : ScalarLabel → Colour N R) (hw : ∀ μ ν, p.partialD μ (w ν) = 0)
    (half : R) (hhalf : half+half=1) :
    (∑ ν, w ν • cov p B ν (euler p (weight w) (pack B Y) (.inl ν))) +
    (∑ I, bracket (Y I) (euler p (weight w) (pack B Y) (.inr I))) = 0 := by
  have d : ∀ μ i, p.partialD μ (weight w i) = 0 := by
    intro μ i; cases i with
    | inl ν => exact hw μ ν
    | inr _ => exact p.one' _
  have h := noether_identity p (weight w) (pack B Y) d half hhalf
  simpa only [Fintype.sum_sum_type, weight, Sum.elim_inl, Sum.elim_inr, coupled_spacetime,
    coupled_internal, one_smul] using h

theorem euclidWeight_const (p : Chart R) (μ ν : Space) :
    p.partialD μ (euclidWeight ν) = 0 := p.one' _
theorem lorentzWeight_const (p : Chart R) (μ ν : Space) :
    p.partialD μ (lorentzWeight ν) = 0 := by
  by_cases h : ν = 0 <;> simp [lorentzWeight, h, p.one']

/-- Applies e.g. to a compact-support variation after ordinary Stokes, or to a
periodic domain. Stokes here is an explicit input, not a hidden theorem about
a manifold in the generic coefficient ring. -/
theorem integrated_first_variation {S : Type*} [AddCommGroup S] (int : R →+ S)
    (p : Chart R) (k : R) (w : Label → R) (C a : Bosons N R)
    (hflux : int (boundary p k w C a) = 0) :
    int (firstDensity p k w C a) = -int (bulk p k w C a) := by
  rw [first_variation, map_sub, hflux, zero_sub]

theorem stationary_when_euler_zero {S : Type*} [AddCommGroup S] (int : R →+ S)
    (p : Chart R) (k : R) (w : Label → R) (C a : Bosons N R)
    (hflux : int (boundary p k w C a) = 0) (he : ∀ j, euler p w C j = 0) :
    int (firstDensity p k w C a) = 0 := by
  rw [integrated_first_variation int p k w C a hflux]
  simp [bulk, he, pair]

#print axioms noether_components
#print axioms stationary_when_euler_zero
end AdS5CFT4.Gauge
