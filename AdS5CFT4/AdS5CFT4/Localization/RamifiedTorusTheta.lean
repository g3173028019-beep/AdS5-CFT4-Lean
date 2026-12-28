import AdS5CFT4.Localization.RamifiedTorusHarmonic
import AdS5CFT4.Localization.SphereU1HeatSpectrum
/-! # Actual compact ramified harmonic flux sums
The original complex theta weight has true summable norm. The shifts
are arbitrary real torus characteristics, not restricted to rational
ones or small values. -/
noncomputable section
open Real Complex Filter
open scoped Topology
namespace AdS5CFT4.Localization.RamifiedTorus
abbrev Pair := ℤ×ℤ
def theta (d x y a e : ℝ) : ℂ :=
  ∑' p : Pair,weight d x y a e p.1 p.2
def dualWeight (d x y a e : ℝ) (p : Pair) : ℝ :=
  Real.exp (-π*d/y*(((p.2:ℝ)+e-x*((p.1:ℝ)-a))^2+(y*((p.1:ℝ)-a))^2))
def dualTheta (d x y a e : ℝ) : ℝ :=
  ∑' p : Pair,dualWeight d x y a e p
theorem shifted_gauss_sum {c : ℝ} (hc : 0<c) (a : ℝ) :
    Summable (fun m : ℤ ↦ Real.exp (-c*((m:ℝ)-a)^2)) := by
  apply ((SphereU1HeatSpectrum.gauss_sum (show 0<c/2 by positivity)).mul_left
    (Real.exp (c*a^2))).of_nonneg_of_le (fun m ↦ Real.exp_nonneg _)
  intro m
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have H := mul_nonneg hc.le (sq_nonneg ((m:ℝ)-2*a))
  nlinarith only [H]
theorem actual_weight_norm (d x y a e : ℝ) (m n : ℤ) :
    ‖weight d x y a e m n‖=Real.exp (-π*y*(d*((m:ℝ)-a)^2+d⁻¹*(n:ℝ)^2)) := by
  unfold weight;rw [Complex.norm_exp,Complex.add_re,Complex.ofReal_re]
  have H : (2*π*Complex.I*(((x*((m:ℝ)-a)-e)*(n:ℝ):ℝ):ℂ)).re=0 := by
    simp [Complex.mul_re,Complex.mul_im]
  rw [H,add_zero]
theorem weight_norm_summable {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    Summable (fun p : Pair ↦ ‖weight d x y a e p.1 p.2‖) := by
  have A := shifted_gauss_sum (c:=π*y*d) (by positivity) a
  have B := SphereU1HeatSpectrum.gauss_sum (c:=π*y*d⁻¹) (by positivity)
  apply (A.mul_of_nonneg B (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)).congr
  intro p
  rw [actual_weight_norm,←Real.exp_add]
  congr 1;ring
theorem weight_summable {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    Summable (fun p : Pair ↦ weight d x y a e p.1 p.2) :=
  (weight_norm_summable hd hy x a e).of_norm
theorem gauss_row_summable {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) (m : ℤ) :
    Summable (fun n : ℤ ↦ dualWeight d x y a e (m,n)) := by
  have A := (shifted_gauss_sum (c:=π*d/y) (by positivity) (x*((m:ℝ)-a)-e)).mul_left
    (Real.exp (-π*d/y*(y*((m:ℝ)-a))^2))
  apply A.congr
  intro n
  rw [←Real.exp_add]
  unfold dualWeight
  congr 1;ring
#print axioms weight_norm_summable
#print axioms gauss_row_summable
end AdS5CFT4.Localization.RamifiedTorus
