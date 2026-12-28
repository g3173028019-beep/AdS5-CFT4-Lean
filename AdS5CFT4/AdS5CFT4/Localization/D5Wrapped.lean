import AdS5CFT4.Localization.D5Flux
import AdS5CFT4.Moduli.D3Flux

/-! # Induced D5 determinant, actual S⁴ volume, and string units
Keep the general diagonal Lorentzian tangent coefficients a,b of the
worldsheet; the flux is normalized by their local area. The fixed-latitude
round S⁴ in S⁵ has its four explicit hyperspherical components. The
electric block is antisymmetric, unlike an induced metric. -/
open Real Set Filter MeasureTheory Matrix
open scoped BigOperators Matrix Topology
noncomputable section
namespace AdS5CFT4.Localization.D5Flux

def sphereFour (A B C : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1,(sin A)^2,(sin A*sin B)^2,(sin A*sin B*sin C)^2]

def jac (A B C : ℝ) := (sin A)^3*(sin B)^2*sin C

theorem four_det (A B C : ℝ) : (sphereFour A B C).det=(jac A B C)^2 := by
  simp [sphereFour,Matrix.det_diagonal,Fin.prod_univ_succ,jac];ring

def electricBlock (a b E : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-a,E;-E,b]
def wrapped (a b E θ A B C : ℝ) : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks (electricBlock a b E) 0 0 ((sin θ)^2 • sphereFour A B C)

theorem six_det (a b E θ A B C : ℝ) :
    -(wrapped a b E θ A B C).det=(a*b-E^2)*(sin θ)^8*(jac A B C)^2 := by
  rw [wrapped,Matrix.det_fromBlocks_zero₂₁,electricBlock,Matrix.det_fin_two,Matrix.det_smul,four_det]
  simp;ring

theorem wrapped_density {a b : ℝ} (ha : 0<a) (hb : 0<b) {e : ℝ} (he : e∈Icc (-1:ℝ) 1)
    (θ A B C : ℝ) (hj : 0≤jac A B C) :
    sqrt (-(wrapped a b (e*sqrt (a*b)) θ A B C).det)=
      sqrt (a*b)*(sin θ)^4*jac A B C*sqrt (1-e^2) := by
  have h : 0≤1-e^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr he.2) (show 0≤1+e by linarith [he.1])]
  have ab := mul_pos ha hb
  rw [six_det,mul_pow,sq_sqrt ab.le]
  have id : (a*b-e^2*(a*b))*sin θ^8*jac A B C^2=
      (a*b)*((sin θ)^4)^2*(jac A B C)^2*(1-e^2) := by ring
  rw [id,sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_mul ab.le,sqrt_sq (by positivity),sqrt_sq hj]

/-- Actual polar-coordinate integral on the unit sphere, not its volume
declared as a normalization constant. Endpoints of angular charts have measure zero. -/
def fourArea : ℝ := (∫ A in (0:ℝ)..π,(sin A)^3)*(∫ B in (0:ℝ)..π,(sin B)^2)*
  (∫ C in (0:ℝ)..π,sin C)*(∫ _ in (0:ℝ)..(2*π),(1:ℝ))

theorem four_area : fourArea=8*π^2/3 := by
  have a : (∫ A in (0:ℝ)..π,(sin A)^3)=4/3 := by
    convert (integral_sin_pow_odd 1) using 1 <;> norm_num
  simp [fourArea,a,integral_sin,integral_sin_sq];ring

def scale (L gs α : ℝ) := L^6*fourArea/((2*π)^5*gs*α^3)

theorem quantized_scale {L gs α r : ℝ} (hL : 0<L) (hg : 0<gs) (hα : 0<α) (hr : 0<r)
    (N : ℕ) (flux : AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N) :
    scale L gs α=(N:ℝ)*(L^2/α)/(3*π^2) ∧
    scale L gs α*(2*π*α/L^2)=2*N/(3*π) := by
  have rad := (AdS5CFT4.Moduli.quantized_flux_iff_charge hg hr 1 (L^4) N).mp flux
  have a : scale L gs α=(N:ℝ)*(L^2/α)/(3*π^2) := by
    rw [scale,four_area]
    field_simp
    linear_combination (norm:=ring_nf) 8*rad
  refine ⟨a,?_⟩
  rw [a];field_simp

#print axioms wrapped_density
#print axioms quantized_scale
end AdS5CFT4.Localization.D5Flux
