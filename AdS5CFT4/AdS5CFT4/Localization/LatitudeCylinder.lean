import AdS5CFT4.Moduli.D3SchwingerQuartic
import Mathlib.NumberTheory.ZetaValues
/-! # Finite residual energy of the common asymptotic GS cylinder
Eight periodic bosons and eight antiperiodic fermions. Their vacuum pieces
cancel; the Casimir normalisation comes from actual positive thermal modes. -/
open Filter Real MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LatitudeCylinder
def density (p : ℝ) := 8*p*(coth (π*p)-tanh (π*p))
def term (n : ℕ) (p : ℝ) := 32*p*exp (-((2*π*(2*(n:ℝ)+1))*p))
theorem mode_integral (n : ℕ) : (∫ p in Ioi (0:ℝ),term n p)=(8/π^2)/(2*(n:ℝ)+1)^2 := by
  have H:=AdS5CFT4.Moduli.Schwinger.first_moment (m:=2*π*(2*(n:ℝ)+1)) (by positivity)
  have E (p : ℝ) : term n p=32*(p*exp (-(2*π*(2*(n:ℝ)+1))*p)) := by unfold term;rw [neg_mul];ring
  rw [funext E,integral_const_mul,H];field_simp [pi_ne_zero,show 2*(n:ℝ)+1≠0 by positivity];ring
theorem modes {p : ℝ} (hp : 0<p) : HasSum (fun n ↦term n p) (density p) := by
  let x:=π*p
  let q:=exp (-2*x)
  have hx : 0<x := mul_pos pi_pos hp
  have hq : 0<q := exp_pos _
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have H:=(hasSum_geometric_of_lt_one (sq_nonneg q) (show q^2<1 by nlinarith [mul_self_lt_mul_self hq.le hq1])).mul_left (32*p*q)
  have E (n : ℕ) : 32*p*q*(q^2)^n=term n p := by
    unfold term q x;rw [←Real.exp_nat_mul,← Real.exp_natCast_mul,mul_assoc,←Real.exp_add];congr 2;norm_num;ring
  rw [funext E] at H
  convert H using 1
  change 8*p*(coth x-tanh x)=32*p*q*(1-q^2)⁻¹
  have T : coth x-tanh x=2/sinh (2*x) := by
    rw [Real.coth_eq_cosh_div_sinh,Real.tanh_eq_sinh_div_cosh,Real.sinh_two_mul]
    field_simp [(Real.sinh_pos_iff.mpr hx).ne',(Real.cosh_pos x).ne']
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  have ei : exp (2*x)=q⁻¹ := by unfold q;rw [←Real.exp_neg];congr 1;ring
  have eq : exp (-(2*x))=q := by unfold q;congr 1;ring
  rw [T,Real.sinh_eq,ei,eq]
  have d : 1-q^2≠0 := by nlinarith [mul_self_lt_mul_self hq.le hq1]
  field_simp [hq.ne',d];ring
theorem odd_sum : HasSum (fun n : ℕ ↦ 1/(2*(n:ℝ)+1)^2) (π^2/8) := by
  let f:=fun n : ℕ ↦ 1/(n:ℝ)^2
  have E:=hasSum_zeta_two.mul_left (1/4:ℝ)
  have eqn (n : ℕ) : (1/4:ℝ)*(1/(n:ℝ)^2)=f (2*n) := by dsimp [f];push_cast;ring
  rw [funext eqn] at E
  have O : Summable fun n : ℕ ↦ f (2*n+1) := hasSum_zeta_two.summable.comp_injective
    ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have A:=(E.even_add_odd (f:=f) O.hasSum).unique hasSum_zeta_two
  have D : ∑' n : ℕ, f (2*n+1)=π^2/8 := by linarith
  have T:=O.hasSum;rw [D] at T;simpa [f] using T
theorem residual_energy : (∫ p in Ioi (0:ℝ),density p)=1 := by
  let μ:=volume.restrict (Ioi (0:ℝ))
  have H (n : ℕ) : Integrable (term n) μ := Integrable.of_integral_ne_zero (by
    change (∫ p in Ioi (0:ℝ),term n p)≠0;rw [mode_integral];positivity)
  have D (n : ℕ) : (∫ p in Ioi (0:ℝ),‖term n p‖)=(8/π^2)/(2*(n:ℝ)+1)^2 := by
    rw [←mode_integral];apply setIntegral_congr_fun measurableSet_Ioi;intro p hp
    dsimp only;rw [Real.norm_eq_abs,abs_of_nonneg];unfold term;positivity [hp.out]
  have S:=odd_sum.mul_left (8/π^2)
  simp only [←mul_div_assoc,mul_one] at S
  have T:=hasSum_integral_of_summable_integral_norm H (show Summable _ from by simpa only [μ,D] using S.summable)
  change HasSum (fun n ↦ ∫ p in Ioi (0:ℝ),term n p) (∫ p in Ioi (0:ℝ), ∑' n, term n p) at T
  rw [setIntegral_congr_fun measurableSet_Ioi (fun p hp ↦(modes hp).tsum_eq)] at T
  simp only [mode_integral] at T
  rw [T.unique S];field_simp [pi_ne_zero]
#print axioms residual_energy
end AdS5CFT4.Localization.LatitudeCylinder


