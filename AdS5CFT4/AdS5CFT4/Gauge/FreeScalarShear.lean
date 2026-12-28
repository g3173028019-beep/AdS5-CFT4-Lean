import AdS5CFT4.Gauge.StressTrace
import AdS5CFT4.Gauge.CenterSplit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Free scalar shear component of the stress two-point function

This separated-point, free Gaussian calculation is independent of the anomaly
weight table. Differentiate the actual scalar Green kernel κ/|x-y|² in the two
transverse directions (up to four derivatives), then Wick-contract the improved
shear component T₁₂. No contact terms or interacting correlators are included.
Compare H. Osborn and A. Petkou, arXiv:hep-th/9307010. -/
namespace AdS5CFT4.Gauge.FreeScalar
noncomputable section

open AdS5CFT4.Gauge
open scoped BigOperators
section Embedding
variable {R : Type*} [CommRing R]
/-- One colour and one of the six scalars, with the other fields set to zero.
This is an actual restriction of the matrix stress, not a stress ansatz. -/
def oneScalar (φ : R) : ScalarLabel → Colour 1 R := fun I => if I=0 then φ • 1 else 0

private theorem cov_oneScalar (p : Chart R) (μ : Space) (φ : R) (I : ScalarLabel) :
    cov p (fun _ => 0) μ (oneScalar φ I) =
      if I=0 then (p.partialD μ φ) • 1 else 0 := by
  by_cases h : I=0
  · simp only [oneScalar,h,↓reduceIte,cov,bracket,zero_mul,mul_zero,sub_zero,add_zero]
    exact d_centre p (.inl μ) φ
  · simp [oneScalar,h,cov,bracket]

private theorem pair_scalar (a b : R) : pair (a • (1 : Colour 1 R)) (b • 1) = a*b := by
  simp [pair,Matrix.trace_one,mul_comm]

theorem oneScalar_shear_eq (p : Chart R) (φ : R) (μ ν : Space) (hne : μ ≠ ν) :
    improved12 p (fun _ => 0) (oneScalar φ) μ ν =
      8*(p.partialD μ φ)*(p.partialD ν φ) - 4*φ*(p.partialD μ (p.partialD ν φ)) := by
  have sq : scalarPair (oneScalar φ) = φ*φ := by
    unfold scalarPair
    rw [Finset.sum_eq_single 0]
    · simp [oneScalar,pair_scalar]
    · intro i _ hi; simp [oneScalar,hi,pair]
    · simp
  have row : stressRow p (pack (fun _ => 0) (oneScalar φ)) μ ν =
      p.partialD μ φ * p.partialD ν φ := by
    simp only [stressRow,Fintype.sum_sum_type,tensor_spacetime,tensor_mixed,cov_oneScalar]
    have z (i : Space) : curv p (fun _ => (0 : Colour 1 R)) μ i = 0 := by simp [curv,bracket]
    simp only [z,pair,zero_mul,Matrix.trace_zero,Finset.sum_const_zero,zero_add]
    rw [Finset.sum_eq_single 0]
    · exact pair_scalar _ _
    · intro i _ hi; simp [hi]
    · simp
  simp only [improved12,row,delta,hne,↓reduceIte,mul_zero,zero_mul,sub_zero,zero_sub,sq,
    p.leibniz,map_add]
  ring
end Embedding

/-- With the separation along a third axis, a is the squared length not
in the transverse x direction. Powers above one arise upon differentiating. -/
def radial (κ a : ℝ) (n : ℕ) (x : ℝ) := κ/(a+x^2)^n

theorem radial_hasDeriv (κ a : ℝ) (ha : 0<a) (n : ℕ) (x : ℝ) :
    HasDerivAt (radial κ a (n+1)) (x*radial (-2*(n+1)*κ) a (n+2) x) x := by
  have hx : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
  have ht : HasDerivAt (fun y : ℝ => a+y^2) (2*x) x := hx.const_add a
  have hh := (hasDerivAt_const x κ).div (ht.pow (n+1)) (pow_ne_zero _ (by positivity))
  apply hh.congr_deriv
  change (0*(a+x^2)^(n+1) - κ*((n+1:ℕ)*(a+x^2)^(n+1-1)*(2*x))) /
    ((a+x^2)^(n+1))^2 = x * ((-2*(n+1)*κ)/(a+x^2)^(n+2))
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,zero_mul,zero_sub,pow_succ]
  field_simp [show a+x^2 ≠ 0 by positivity]

theorem radial_first (κ a : ℝ) (ha : 0<a) (n : ℕ) :
    deriv (radial κ a (n+1)) 0 = 0 := by rw [(radial_hasDeriv κ a ha n 0).deriv, zero_mul]

theorem radial_second (κ a : ℝ) (ha : 0<a) (n : ℕ) :
    deriv (deriv (radial κ a (n+1))) 0 = -2*(n+1)*κ/a^(n+2) := by
  have h : deriv (radial κ a (n+1)) = fun x => x*radial (-2*(n+1)*κ) a (n+2) x :=
    funext fun x => (radial_hasDeriv κ a ha n x).deriv
  rw [h]
  have hh := ((hasDerivAt_id (0:ℝ)).mul (radial_hasDeriv (-2*(n+1)*κ) a ha (n+1) 0)).deriv
  change deriv (fun x => x*radial (-2*(n+1)*κ) a (n+2) x) 0 = _ at hh
  rw [hh]; simp [radial]

def dAt (order : ℕ) (f : ℝ → ℝ) := (deriv^[order] f) 0
/-- Translation invariance uses the x−y separation. The sign for derivatives
at the right point is inserted separately in `contraction`. -/
def jet (κ t : ℝ) (nx ny : ℕ) := dAt ny (fun y => dAt nx (radial κ (t^2+y^2) 1))

private theorem jet_x0 (κ t : ℝ) (j : ℕ) : jet κ t 0 j = dAt j (radial κ (t^2) 1) := by
  unfold jet; congr 1; funext y; simp [dAt,radial]

private theorem jet_x1 (κ t : ℝ) (ht : t ≠ 0) (j : ℕ) :
    jet κ t 1 j = dAt j (fun _ => 0) := by
  unfold jet; congr 1; funext y
  exact radial_first κ _ (by positivity) 0

private theorem jet_x2 (κ t : ℝ) (ht : t ≠ 0) (j : ℕ) :
    jet κ t 2 j = dAt j (radial (-2*κ) (t^2) 2) := by
  unfold jet; congr 1; funext y
  change deriv (deriv (radial κ (t^2+y^2) 1)) 0 = _
  simpa only [Nat.cast_zero,zero_add,mul_one,radial] using
    radial_second κ (t^2+y^2) (by positivity) 0

private theorem dat0 (κ a : ℝ) (n : ℕ) : dAt 0 (radial κ a n) = κ/a^n := by simp [dAt,radial]
private theorem dat1 (κ a : ℝ) (ha : 0<a) (n : ℕ) : dAt 1 (radial κ a (n+1)) = 0 :=
  radial_first κ a ha n
private theorem dat2 (κ a : ℝ) (ha : 0<a) (n : ℕ) : dAt 2 (radial κ a (n+1)) =
    -2*(n+1)*κ/a^(n+2) := radial_second κ a ha n

inductive Letter | plain | u | v | uv
def uOrder : Letter → ℕ | .u | .uv => 1 | _ => 0
def vOrder : Letter → ℕ | .v | .uv => 1 | _ => 0
def contraction (κ t : ℝ) (a b : Letter) :=
  (-1:ℝ)^(uOrder b+vOrder b) * jet κ t (uOrder a+uOrder b) (vOrder a+vOrder b)

def gaussianShearPair (κ t : ℝ) (a b c d : Letter) :=
  contraction κ t a c * contraction κ t b d + contraction κ t a d * contraction κ t b c

/-- T₁₂=(2/3)∂₁φ ∂₂φ−(1/3)φ∂₁∂₂φ; the normal-ordered connected contraction. -/
def scalarShear (κ t : ℝ) :=
  (2/3:ℝ)^2 * gaussianShearPair κ t .u .v .u .v -
  (2/9:ℝ) * (gaussianShearPair κ t .u .v .plain .uv + gaussianShearPair κ t .plain .uv .u .v) +
  (1/3:ℝ)^2 * gaussianShearPair κ t .plain .uv .plain .uv

theorem shear_at_separation (κ t : ℝ) (ht : t ≠ 0) :
    scalarShear κ t = (8/3)*κ^2/t^8 := by
  have pos : 0<t^2 := by positivity
  simp only [scalarShear,gaussianShearPair,contraction,uOrder,vOrder,Nat.reduceAdd,zero_add,
    mul_zero,add_zero,one_mul,pow_one,pow_zero,jet_x0,jet_x1 κ t ht,jet_x2 κ t ht,
    dat0,dat1 _ _ pos 0,dat2 _ _ pos 0,dat1 _ _ pos 1,dat2 _ _ pos 1]
  simp [dAt]
  field_simp [ht]
  ring

/-- At noncoincident separation normal to the 1-2 plane the conformal tensor
structure I₁₂,₁₂ equals 1/2. The resulting scalar C_T is 1/(3π⁴). -/
theorem scalar_CT (t : ℝ) (ht : t ≠ 0) :
    2*t^8*scalarShear (1/(4*Real.pi^2)) t = 1/(3*Real.pi^4) := by
  rw [shear_at_separation _ _ ht]
  field_simp [ht, Real.pi_ne_zero]
  ring

#print axioms oneScalar_shear_eq
#print axioms shear_at_separation
#print axioms scalar_CT
end
end AdS5CFT4.Gauge.FreeScalar
