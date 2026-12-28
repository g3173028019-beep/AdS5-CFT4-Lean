import AdS5CFT4.Localization.CanonicalTracefree
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-! # True finite-coupling Fermi occupation and the chemical potential
The tangent inequality is global for each single energy; integrating
gives a canonical minimizer whenever its actual occupancy is ν. At
half-filling spectral reflection fixes the chemical potential exactly. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.Sommerfeld
open D5Flux D5Occupation D5Dictionary

def occ (x : ℝ) := exp x/(1+exp x)
def fill (b μ : ℝ) := angular 0 π (fun x ↦ occ (b*(x-μ)))

theorem occ_reflect (x : ℝ) : occ (-x)=1-occ x := by
  unfold occ;rw [exp_neg];field_simp;ring

theorem tangent {b : ℝ} (hb : 0<b) (x μ η : ℝ) :
    soft b (x-μ) + occ (b*(x-μ))*(μ-η) ≤ soft b (x-η) := by
  let s := b*(x-μ)
  let v := b*(μ-η)
  let p := occ s
  have P : 0<p := div_pos (exp_pos _) (by positivity)
  have Q : 0<1-p := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [exp_pos s]))
  have j := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ v) Q.le P.le (show 1-p+p=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at j
  have eq : (1-p+p*exp v)*(1+exp s)=1+exp (s+v) := by
    unfold p occ;rw [exp_add];field_simp;ring
  have e := mul_le_mul_of_nonneg_right j (show 0≤1+exp s by positivity)
  rw [eq] at e
  have l := log_le_log (mul_pos (exp_pos _) (by positivity)) e
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp] at l
  have sv : s+v=b*(x-η) := by unfold s v;ring
  rw [sv] at l
  unfold soft;apply (le_div_iff₀ hb).mpr
  change (log (1+exp s)/b+p*(μ-η))*b≤_
  calc
    _=p*v+log (1+exp s) := by unfold v;field_simp;ring
    _≤_ := l

private theorem continuous_soft (b μ : ℝ) : Continuous (fun x ↦ soft b (x-μ)) := by
  unfold soft;fun_prop (disch := intro x;positivity)
private theorem continuous_occ (b μ : ℝ) : Continuous (fun x ↦ occ (b*(x-μ))) := by
  unfold occ;fun_prop (disch := intro x;positivity)

theorem grand_tangent {b : ℝ} (hb : 0<b) (ν μ η : ℝ) :
    grand b ν μ+(ν-fill b μ)*(η-μ)≤grand b ν η := by
  let w := fun t : ℝ ↦ sin t^2
  let f := fun μ t ↦ w t*soft b (cos t-μ)
  let g := fun t ↦ w t*occ (b*(cos t-μ))
  have C (s : ℝ) : Continuous (f s) := (by fun_prop : Continuous w).mul ((continuous_soft b s).comp continuous_cos)
  have D : Continuous g := (by fun_prop : Continuous w).mul ((continuous_occ b μ).comp continuous_cos)
  have pt (t : ℝ) : f μ t + g t*(μ-η) ≤ f η t := by
    have h := mul_le_mul_of_nonneg_left (tangent hb (cos t) μ η) (sq_nonneg (sin t))
    unfold f g w; nlinarith only [h]
  have H := intervalIntegral.integral_mono (μ:=volume) pi_pos.le (((C μ).add (D.mul continuous_const)).intervalIntegrable ..)
    ((C η).intervalIntegrable ..) pt
  change (∫ t in 0..π, f μ t + g t*(μ-η)) ≤ ∫ t in 0..π, f η t at H
  rw [intervalIntegral.integral_add ((C μ).intervalIntegrable ..) (D.intervalIntegrable .. |>.mul_const (μ-η)),
    intervalIntegral.integral_mul_const] at H
  have q := mul_le_mul_of_nonneg_left H (by positivity : (0:ℝ)≤2/π)
  unfold grand fill angular
  change ν*μ+(2/π)*(∫ t in 0..π,f μ t)+(ν-2/π*(∫ t in 0..π,g t))*(η-μ)≤ν*η+2/π*(∫ t in 0..π,f η t)
  nlinarith only [q]

theorem equilibrium {b : ℝ} (hb : 0<b) (μ : ℝ) : free b (fill b μ)=grand b (fill b μ) μ := by
  apply IsLeast.csInf_eq
  refine ⟨⟨μ,rfl⟩,?_⟩;rintro _ ⟨η,rfl⟩;simpa using grand_tangent hb (fill b μ) μ η

theorem half_filling (b : ℝ) : fill b 0=1/2 := by
  let w := fun θ : ℝ ↦ sin θ^2
  let g := fun θ ↦ w θ*occ (b*cos θ)
  have D : Continuous g := by unfold g w occ;fun_prop (disch := intro x;positivity)
  have refl := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=π) g π
  simp only [sub_self,sub_zero] at refl
  have e (θ : ℝ) : g (π-θ)=w θ-g θ := by unfold g w;rw [sin_pi_sub,cos_pi_sub,mul_neg,occ_reflect];ring
  simp_rw [e] at refl
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;unfold w;fun_prop) (D.intervalIntegrable ..)] at refl
  have hi : (2/π)*(∫ t in 0..π,w t)=1 := by
    unfold w;rw [integral_sin_sq];simp
  unfold fill angular;simp only [sub_zero]
  change (2/π)*(∫ t in 0..π,g t)=1/2
  linear_combination (norm:=ring_nf) hi/2 + (-(2/π)/2)*refl

theorem half_free {b : ℝ} (hb : 0<b) : free b (1/2)=angular 0 π (soft b) := by
  have q := equilibrium hb 0
  rw [half_filling] at q;simpa [grand] using q
#print axioms half_free
end AdS5CFT4.Localization.Sommerfeld
