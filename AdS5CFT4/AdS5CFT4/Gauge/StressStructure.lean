import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! # Traceless conserved spin-two two-point structure in arbitrary flat dimension

Extracted from the separated-chart inversion calculus of the 4/3 project's
`AdS4CFT3.SpinCorrelator`. The old dimension-dependent coefficients (including
the trace subtraction and divergence) are **derived in d** rather than reused
at their 3d values. Only the local Euclidean kinematics is transferred.
No Ward contact term or operator existence is asserted by this module. -/
noncomputable section
namespace AdS5CFT4.Gauge.TT
open Real Set Filter
abbrev V (d : ℕ) := Fin d → ℝ
variable {d : ℕ}
def δ (i j : Fin d) : ℝ := if i=j then 1 else 0
def dot (x y : V d) : ℝ := ∑ i, x i*y i
def sqr (x : V d) : ℝ := dot x x
def shift (x : V d) (m : Fin d) (t : ℝ) : V d := fun i => x i+t*δ m i
def partialD (m : Fin d) (F : V d→ℝ) (x : V d) : ℝ := deriv (fun t => F (shift x m t)) 0
def PartialAt (m : Fin d) (F : V d→ℝ) (x : V d) (a : ℝ) : Prop :=
  HasDerivAt (fun t => F (shift x m t)) a 0

@[simp] lemma shift_zero (x : V d) (m : Fin d) : shift x m 0=x := by ext; simp [shift]
lemma delta_symm (i j : Fin d) : δ i j = δ j i := by simp [δ,eq_comm]
lemma sqr_sum (x : V d) : sqr x = ∑ i, x i^2 := by simp [sqr,dot,pow_two]
lemma sqr_pos {x : V d} (hx : x≠0) : 0<sqr x := by
  rw [sqr_sum]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

lemma dot_shift (k x : V d) (m : Fin d) (t : ℝ) : dot k (shift x m t)=dot k x+t*k m := by
  simp only [dot,shift,mul_add,Finset.sum_add_distrib]
  congr 1
  simp [δ,mul_ite,mul_comm]

lemma sqr_shift (x : V d) (m : Fin d) (t : ℝ) :
    sqr (shift x m t) = sqr x + 2*x m*t+t^2 := by
  rw [sqr_sum,sqr_sum]
  simp only [shift,add_sq,Finset.sum_add_distrib,mul_pow]
  simp [δ,mul_ite,apply_ite (·^2)]

lemma coord_has (x : V d) (m i : Fin d) : PartialAt m (fun y => y i) x (δ m i) := by
  change HasDerivAt (fun t : ℝ => x i+t*δ m i) _ _
  apply ((hasDerivAt_const (0:ℝ) (x i)).fun_add ((hasDerivAt_id 0).mul_const (δ m i))).congr_deriv
  simp

lemma sqr_has (x : V d) (m : Fin d) : PartialAt m sqr x (2*x m) := by
  unfold PartialAt
  simp_rw [sqr_shift]
  convert ((hasDerivAt_const (0:ℝ) (sqr x)).fun_add ((hasDerivAt_id 0).const_mul (2*x m))).fun_add
    ((hasDerivAt_id (0:ℝ)).fun_pow 2) using 1 <;> first | rfl | norm_num

/-- Orthogonal reflection carried by centered inversion; the derivative of
    x↦x/|x|² has this as its matrix after removing the factor 1/|x|². -/
def reflection (x : V d) (i j : Fin d) : ℝ := δ i j-2*x i*x j/sqr x

lemma reflection_symm (x : V d) (i j : Fin d) : reflection x i j=reflection x j i := by
  unfold reflection; rw [delta_symm i j]; ring

lemma inversion_differential {x : V d} (hx : x≠0) (m i : Fin d) :
    partialD m (fun y => y i/sqr y) x = reflection x m i/sqr x := by
  have h := (coord_has x m i).fun_div (sqr_has x m) (by simpa using (sqr_pos hx).ne')
  change deriv _ 0 = _
  rw [h.deriv]
  simp only [shift_zero,reflection]
  field_simp [(sqr_pos hx).ne']

def reflectD (x : V d) (m i j : Fin d) : ℝ :=
  -2*(δ m i*x j+x i*δ m j)/sqr x + 4*x i*x j*x m/(sqr x)^2

lemma reflection_has {x : V d} (hx : x≠0) (m i j : Fin d) :
    PartialAt m (fun y => reflection y i j) x (reflectD x m i j) := by
  have h := (hasDerivAt_const (0:ℝ) (δ i j)).sub
    ((((coord_has x m i).const_mul 2).mul (coord_has x m j)).fun_div (sqr_has x m)
      (by simpa using (sqr_pos hx).ne'))
  apply h.congr_deriv
  simp only [Pi.mul_apply,shift_zero,reflectD]
  field_simp [(sqr_pos hx).ne']
  ring

lemma power_has (dim : ℝ) {x : V d} (hx : x≠0) (m : Fin d) :
    PartialAt m (fun y => (sqr y)^(-dim)) x ((sqr x)^(-dim)*(-2*dim*x m/sqr x)) := by
  have hp := sqr_pos hx
  have h := (sqr_has x m).rpow_const (p:=-dim) (Or.inl (show sqr (shift x m 0)≠0 by simpa using hp.ne'))
  apply h.congr_deriv
  simp only [shift_zero,Real.rpow_sub_one hp.ne']
  ring

lemma reflect_radial {x : V d} (hx : x≠0) (j : Fin d) :
    (∑ i, x i*reflection x i j) = -x j := by
  unfold reflection
  have he (i : Fin d) : x i*(δ i j-2*x i*x j/sqr x) =
      x i*δ i j-(x i*x i)*(2*x j/sqr x) := by ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul]
  change _ - sqr x * _ = _
  simp [δ,mul_ite]
  field_simp [(sqr_pos hx).ne']
  ring

lemma reflect_div {x : V d} (hx : x≠0) (j : Fin d) :
    (∑ i, reflectD x i i j) = -2*((d:ℝ)-1)*x j/sqr x := by
  have he (i : Fin d) : reflectD x i i j =
      -2*x j/sqr x -(x i*δ i j)*(2/sqr x) + (x i*x i)*(4*x j/(sqr x)^2) := by
    unfold reflectD
    rw [show δ i i=1 by simp [δ]]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul]
  change _ - _ + sqr x * _ = _
  simp [δ,mul_ite]
  field_simp [(sqr_pos hx).ne']
  ring

lemma reflection_orthogonal {x : V d} (hx : x≠0) (k l : Fin d) :
    (∑ i, reflection x i k*reflection x i l) = δ k l := by
  have he (i : Fin d) : reflection x i k*reflection x i l =
    (δ i k)*reflection x i l-(x i*reflection x i l)*(2*x k/sqr x) := by
    rw [show reflection x i k = δ i k-2*x i*x k/sqr x from rfl]; ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,reflect_radial hx]
  have hsum : (∑ i, δ i k*reflection x i l) = reflection x k l := by simp [δ,ite_mul]
  rw [hsum,reflection]; ring

lemma reflection_direction {x : V d} (hx : x≠0) (j k l : Fin d) :
    (∑ i, reflection x i k*reflectD x i j l) =
      -2*(reflection x j k*x l+x j*δ l k)/sqr x := by
  have he (i : Fin d) : reflection x i k*reflectD x i j l =
    (reflection x i k*δ i j)*(-2*x l/sqr x) +
    (reflection x i k*δ i l)*(-2*x j/sqr x) +
    (x i*reflection x i k)*(4*x j*x l/(sqr x)^2) := by unfold reflectD; ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [reflect_radial hx]
  have e (a : Fin d) : (∑ i, reflection x i k*δ i a)=reflection x a k := by simp [δ,mul_ite]
  rw [e,e,show reflection x l k = δ l k-2*x l*x k/sqr x from rfl]
  field_simp [(sqr_pos hx).ne']
  ring

def shape (x : V d) (i j k l : Fin d) : ℝ :=
  (reflection x i k*reflection x j l+reflection x i l*reflection x j k)/2-δ i j*δ k l/(d:ℝ)

def shapeD (x : V d) (m i j k l : Fin d) : ℝ :=
  (reflectD x m i k*reflection x j l+reflection x i k*reflectD x m j l+
   (reflectD x m i l*reflection x j k+reflection x i l*reflectD x m j k))/2

lemma shape_has {x : V d} (hx : x≠0) (m i j k l : Fin d) :
    PartialAt m (fun y => shape y i j k l) x (shapeD x m i j k l) := by
  have h := ((((reflection_has hx m i k).fun_mul (reflection_has hx m j l)).fun_add
    ((reflection_has hx m i l).fun_mul (reflection_has hx m j k))).div_const 2).sub_const (δ i j*δ k l/(d:ℝ))
  simpa only [PartialAt,shape,shapeD,shift_zero] using h

lemma shape_trace {x : V d} (hx : x≠0) (k l : Fin d) : (∑ i, shape x i i k l) = 0 := by
  have he (i : Fin d) : shape x i i k l = reflection x i k*reflection x i l - δ k l/(d:ℝ) := by
    unfold shape
    rw [show δ i i=1 by simp [δ]]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,reflection_orthogonal hx]
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt).ne'
  simp [hd, mul_div_cancel₀, mul_div_assoc', mul_comm]

/-- Combination multiplying the nonconservation factor Δ−d. -/
def tensorVector (x : V d) (j k l : Fin d) :=
  x k*reflection x j l+x l*reflection x j k+(2/(d:ℝ))*x j*δ k l

lemma shape_radial {x : V d} (hx : x≠0) (j k l : Fin d) :
    (∑ i, x i*shape x i j k l) = -tensorVector x j k l/2 := by
  have he (i : Fin d) : x i*shape x i j k l =
    (x i*reflection x i k)*(reflection x j l/2)+(x i*reflection x i l)*(reflection x j k/2)-
    (x i*δ i j)*(δ k l/(d:ℝ)) := by unfold shape; ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [reflect_radial hx,reflect_radial hx]
  have he' : (∑ i, x i*δ i j)=x j := by simp [δ,mul_ite]
  rw [he',tensorVector]
  ring

lemma shape_div {x : V d} (hx : x≠0) (j k l : Fin d) :
    (∑ i, shapeD x i i j k l) = -(d:ℝ)*tensorVector x j k l/sqr x := by
  simp only [shapeD,← Finset.sum_div,Finset.sum_add_distrib,← Finset.sum_mul,
    reflect_div hx,reflection_direction hx]
  rw [delta_symm l k,tensorVector]
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
  field_simp [hd,(sqr_pos hx).ne'] <;> ring

def tensorTwo (dim : ℝ) (x : V d) (i j k l : Fin d) := (sqr x)^(-dim)*shape x i j k l

theorem tensorTwo_traceless (dim : ℝ) {x : V d} (hx : x≠0) (k l : Fin d) :
    (∑ i, tensorTwo dim x i i k l) = 0 := by simp only [tensorTwo,← Finset.mul_sum,shape_trace hx,mul_zero]

lemma tensorTwo_partial (dim : ℝ) {x : V d} (hx : x≠0) (m i j k l : Fin d) :
    partialD m (fun y => tensorTwo dim y i j k l) x =
      (sqr x)^(-dim)*((-2*dim*x m/sqr x)*shape x i j k l+shapeD x m i j k l) := by
  have h := (power_has dim hx m).fun_mul (shape_has hx m i j k l)
  change deriv _ 0 = _
  apply HasDerivAt.deriv
  apply h.congr_deriv
  simp only [shift_zero]
  ring

theorem tensor_divergence (dim : ℝ) {x : V d} (hx : x≠0) (j k l : Fin d) :
    (∑ i, partialD i (fun y => tensorTwo dim y i j k l) x) =
      (dim-(d:ℝ))*(sqr x)^(-dim)*tensorVector x j k l/sqr x := by
  simp_rw [tensorTwo_partial dim hx]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,shape_div hx]
  have he (i : Fin d) : (-2*dim*x i/sqr x)*shape x i j k l = (-2*dim/sqr x)*(x i*shape x i j k l) := by ring
  simp_rw [he]
  rw [← Finset.mul_sum,shape_radial hx]
  ring

theorem stress_tensor_conserved {x : V d} (hx : x≠0) (j k l : Fin d) :
    (∑ i, partialD i (fun y => tensorTwo (d:ℝ) y i j k l) x) = 0 := by rw [tensor_divergence (d:ℝ) hx]; ring


#print axioms tensor_divergence
#print axioms tensorTwo_traceless
end AdS5CFT4.Gauge.TT
