import AdS5CFT4.Gauge.RealForm

/-! # The free centre of the local bosonic U(N) theory

This is an orthogonal splitting of Lie-algebra-valued fields, *not* an assertion
that the global gauge group is a direct product. A central connection has ordinary
Maxwell curvature, six free scalar gradients, and no commutator interactions.
The factor N follows from unnormalized fundamental trace. -/
namespace AdS5CFT4.Gauge
open scoped BigOperators Matrix
variable {R : Type*} [CommRing R] {N : ℕ}

def centre (a : Label → R) : Bosons N R := fun i => a i • (1 : Colour N R)
def addCentre (C : Bosons N R) (a : Label → R) : Bosons N R := fun i => C i + centre a i
def abelianTensor (p : Chart R) (a : Label → R) (i j : Label) :=
  baseD p i (a j) - baseD p j (a i)
def traceless (C : Bosons N R) := ∀ i, (C i).trace = 0

theorem trace_bracket (X Y : Colour N R) : (bracket X Y).trace=0 := by
  rw [bracket, Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]

theorem scalar_identity_comm (c : R) (X : Colour N R) :
    (c • (1 : Colour N R)) * X = X * (c • (1 : Colour N R)) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one]

theorem d_centre (p : Chart R) (i : Label) (c : R) :
    slotD p i (c • (1 : Colour N R)) = (baseD p i c) • (1 : Colour N R) := by
  cases i with
  | inl μ =>
    apply Matrix.ext; intro r s
    by_cases h : r = s <;> simp [slotD, baseD, entryD_apply, h]
  | inr J => simp [slotD, baseD]

theorem tensor_add_centre (p : Chart R) (C : Bosons N R) (a : Label → R) (i j : Label) :
    tensor p (addCentre C a) i j = tensor p C i j + abelianTensor p a i j • (1 : Colour N R) := by
  simp only [tensor, addCentre, centre, bracket, map_add, d_centre, mul_add, add_mul, abelianTensor,
    sub_smul, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, mul_comm (a i) (a j)]
  abel

theorem coupled_add_centre (p : Chart R) (C : Bosons N R) (a : Label → R) (i : Label)
    (X : Colour N R) : coupled p (addCentre C a) i X = coupled p C i X := by
  simp only [coupled, addCentre, centre, bracket, mul_add, add_mul, scalar_identity_comm]; abel

theorem trace_slotD (p : Chart R) (i : Label) (X : Colour N R) :
    (slotD p i X).trace = baseD p i X.trace := by
  cases i with
  | inl μ => exact (d_trace p μ X).symm
  | inr I => simp [slotD, baseD]

theorem trace_tensor (p : Chart R) (C : Bosons N R) (i j : Label) :
    (tensor p C i j).trace = abelianTensor p (fun a => (C a).trace) i j := by
  simp only [tensor, Matrix.trace_add, Matrix.trace_sub, trace_bracket, add_zero, trace_slotD,
    abelianTensor]

theorem tensor_traceless (p : Chart R) (C : Bosons N R) (h : traceless C) (i j : Label) :
    (tensor p C i j).trace = 0 := by simp [trace_tensor, abelianTensor, h i, h j]

theorem pair_centre (X : Colour N R) (z : R) : pair X (z • 1) = z * X.trace := by
  rw [pair_smul_right]; simp [pair]

theorem pair_centre_square (z : R) :
    pair (z • (1 : Colour N R)) (z • (1 : Colour N R)) = (N:R)*z^2 := by
  simp [pair_centre, Matrix.trace_smul, Matrix.trace_one]; ring

theorem density_centre_split (p : Chart R) (k : R) (w : Label → R) (C : Bosons N R)
    (h : traceless C) (a : Label → R) :
    density p k w (addCentre C a) =
      density p k w C + (N:R) * k * ∑ i, ∑ j, w i*w j * (abelianTensor p a i j)^2 := by
  have sq (i j) : pair (tensor p (addCentre C a) i j) (tensor p (addCentre C a) i j) =
      pair (tensor p C i j) (tensor p C i j) + (N:R) * (abelianTensor p a i j)^2 := by
    rw [tensor_add_centre, pair_add_left, pair_add_right, pair_add_right, pair_centre_square,
      pair_symm (_ • (1 : Colour N R)) (tensor p C i j), pair_centre, tensor_traceless p C h]
    ring
  simp only [density, sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

def centreCoefficient (invN : R) (C : Bosons N R) : Label → R := fun i => invN*(C i).trace
def specialPart (invN : R) (C : Bosons N R) : Bosons N R :=
  fun i => C i - centre (centreCoefficient invN C) i

theorem specialPart_traceless (invN : R) (hn : (N:R)*invN=1) (C : Bosons N R) :
    traceless (specialPart invN C) := by
  intro i
  simp only [specialPart, centre, centreCoefficient, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  calc (C i).trace-invN*(C i).trace*(N:R) = (C i).trace - ((N:R)*invN)*(C i).trace := by ring
       _ = 0 := by rw [hn, one_mul, sub_self]

theorem canonical_colour_split (p : Chart R) (k : R) (w : Label → R) (invN : R)
    (hn : (N:R)*invN=1) (C : Bosons N R) :
    density p k w C = density p k w (specialPart invN C) +
      (N:R) * k * ∑ i, ∑ j, w i*w j * (abelianTensor p (centreCoefficient invN C) i j)^2 := by
  have eq : addCentre (specialPart invN C) (centreCoefficient invN C) = C := by
    funext i; simp [addCentre, specialPart]
  simpa only [eq] using density_centre_split p k w (specialPart invN C)
    (specialPart_traceless invN hn C) (centreCoefficient invN C)

private theorem affine_real_simplify (u b v du dv : Colour N R) (h : u*dv = -(du*v)) :
    u*((-b)*v - dv) = -((u*b-du)*v) := by rw [mul_sub, h]; noncomm_ring

/-- An actual smooth unitary gauge matrix keeps the transformed connection in the
compact real form. This is stronger than covariance in the complexified GL group. -/
theorem unitary_frame_preserves_gauge {B : Connection N Smooth}
    (g : (Colour N Smooth)ˣ) (u : (g : Colour N Smooth)ᴴ = (↑g⁻¹ : Colour N Smooth))
    (h : ∀ μ, (B μ)ᴴ = -B μ) (μ : Space) :
    (changeFrame continuum g B μ)ᴴ = -changeFrame continuum g B μ := by
  have ug : (↑g⁻¹ : Colour N Smooth)ᴴ = (g : Colour N Smooth) := by
    rw [← u, Matrix.conjTranspose_conjTranspose]
  have d := d_mul continuum μ (g : Colour N Smooth) (↑g⁻¹ : Colour N Smooth)
  rw [Units.mul_inv, d_one] at d
  have k : (g : Colour N Smooth) * entryD continuum μ (↑g⁻¹ : Colour N Smooth) =
      -(entryD continuum μ (g : Colour N Smooth) * (↑g⁻¹ : Colour N Smooth)) := by
    rw [eq_neg_iff_add_eq_zero]; simpa only [add_comm] using d.symm
  simp only [changeFrame, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, ug, h,
    ← d_dagger, u]
  exact affine_real_simplify _ _ _ _ _ k

#print axioms canonical_colour_split
#print axioms unitary_frame_preserves_gauge
end AdS5CFT4.Gauge
