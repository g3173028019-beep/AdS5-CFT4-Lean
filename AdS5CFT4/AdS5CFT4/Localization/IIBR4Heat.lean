import AdS5CFT4.Localization.IIBR4Lattice
import AdS5CFT4.Localization.InstantonRadial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-! # Fourier transform of the IIB R⁴ rank-one row
The radial power kernel is a gamma mixture of actual Gaussians. Fubini
and the Gaussian characteristic function give the modified Bessel K₁
Schwinger integral, not merely the exponential weight of its saddle. -/
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace AdS5CFT4.Localization.IIBR4Heat
open IIBR4Lattice

def mix (a x u : ℝ) := (2/sqrt π)*sqrt u*exp (-(x^2+a^2)*u)
def K₁ (z : ℝ) := (1/2)*∫ v in Ioi (0:ℝ),exp (-(z/2)*(v+1/v))

theorem gamma {a : ℝ} (ha : 0<a) (x : ℝ) : weight a x=∫u in Ioi (0:ℝ),mix a x u := by
  let r := x^2+a^2
  have p : 0<r := by dsimp [r];positivity
  have R : (1/r)^(3/2:ℝ)=1/(r*sqrt r) := by
    rw [show (3/2:ℝ)=1/2+1 by norm_num,rpow_add (by positivity),←sqrt_eq_rpow,rpow_one,sqrt_div zero_le_one,sqrt_one];ring
  have G : Gamma (3/2)=sqrt π/2 := by
    rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq];ring
  have E := integral_rpow_mul_exp_neg_mul_Ioi (a:=(3/2:ℝ)) (by norm_num) p
  rw [R,G,show (3/2:ℝ)-1=1/2 by norm_num] at E;simp_rw [←sqrt_eq_rpow] at E
  have M (u : ℝ) : mix a x u=(2/sqrt π)*(sqrt u*exp (-(r*u))) := by unfold mix r;rw [neg_mul];ring
  simp_rw [M];rw [integral_const_mul,E];unfold weight r;field_simp [(sqrt_pos.2 pi_pos).ne'] <;>ring

theorem gaussian_cos (v : ℝ≥0) (k : ℝ) : ∫ x : ℝ,cos (k*x) ∂gaussianReal 0 v=exp (-(v:ℝ)*k^2/2) := by
  let F := fun x : ℝ ↦ Complex.exp ((k*x:ℝ)*Complex.I)
  have I : Integrable F (gaussianReal 0 v) := by
    apply (integrable_const (μ:=gaussianReal 0 v) (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable;unfold F;fun_prop)
    exact Eventually.of_forall (fun x ↦by unfold F;rw [Complex.norm_exp_mul_I];simp)
  have E := charFun_gaussianReal (μ:=0) (v:=v) k
  rw [charFun_apply_real] at E
  have J : (∫x,F x ∂gaussianReal 0 v)= (exp (-(v:ℝ)*k^2/2):ℂ) := by simpa [F,neg_div,Complex.ofReal_exp] using E
  have Z := integral_re I;rw [J] at Z
  have A (x : ℝ) : (F x).re=cos (k*x) := by unfold F;rw [Complex.exp_re];simp
  simpa only [RCLike.re_to_complex,A,Complex.ofReal_re] using Z

theorem heat_transform {u : ℝ} (hu : 0<u) (k : ℝ) :
    (∫ x : ℝ,cos (k*x)*exp (-u*x^2))=sqrt (π/u)*exp (-k^2/(4*u)) := by
  let v : ℝ≥0 := ⟨1/(2*u),by positivity⟩
  have V : (v:ℝ)=1/(2*u) := rfl
  have n : v≠0 := NNReal.coe_ne_zero.mp (by rw [V];positivity)
  have H := gaussian_cos v k
  rw [integral_gaussianReal_eq_integral_smul n] at H
  have P (x : ℝ) : gaussianPDFReal 0 v x•cos (k*x)=(sqrt (π/u))⁻¹*(cos (k*x)*exp (-u*x^2)) := by
    unfold gaussianPDFReal;rw [smul_eq_mul,V,show 2*π*(1/(2*u))=π/u by ring,sub_zero,
      show -(x^2)/(2*(1/(2*u)))= -u*x^2 by field_simp [hu.ne'] <;>ring];ring
  simp_rw [P] at H;rw [integral_const_mul,V,show -(1/(2*u))*k^2/2= -k^2/(4*u) by ring] at H
  have s := sqrt_pos.2 (div_pos pi_pos hu);field_simp [s.ne'] at H;simpa [mul_comm,neg_div] using H

theorem i_mix {a : ℝ} (ha : 0<a) : Integrable (fun p : ℝ×ℝ ↦mix a p.1 p.2) (volume.prod (volume.restrict (Ioi 0))) := by
  apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable;unfold mix;fun_prop)).2
  constructor
  · filter_upwards with x;by_contra bad;have H := gamma ha x;rw [integral_undef bad] at H
    exact (show 0<weight a x by unfold weight;positivity).ne' H
  · apply (integrable_weight ha).congr;filter_upwards with x
    rw [gamma ha];apply setIntegral_congr_fun measurableSet_Ioi;intro t ht
    change mix a x t=‖mix a x t‖;rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤mix a x t by unfold mix;positivity)]

theorem transform {a : ℝ} (ha : 0<a) : (∫ x : ℝ,cos (2*π*x)*weight a x)=(4*π/a)*K₁ (2*π*a) := by
  let F (x u : ℝ) := cos (2*π*x)*mix a x u
  have I : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    exact (i_mix ha).bdd_mul (c:=1) (f:=fun p : ℝ×ℝ ↦cos (2*π*p.1)) (by fun_prop) (Eventually.of_forall (fun p ↦by simpa [norm_eq_abs] using abs_cos_le_one (2*π*p.1)))
  have J : (∫ x : ℝ,cos (2*π*x)*weight a x)=∫ u in Ioi (0:ℝ),2*exp (-a^2*u-π^2/u) := by
    simp_rw [gamma ha,←integral_const_mul];rw [integral_integral_swap I]
    apply setIntegral_congr_fun measurableSet_Ioi;intro u hu;have U := hu.out
    have A (x : ℝ) : cos (2*π*x)*mix a x u=(2/sqrt π*sqrt u*exp (-a^2*u))*(cos (2*π*x)*exp (-u*x^2)) := by
      unfold mix;rw [show -(x^2+a^2)*u= -a^2*u + -u*x^2 by ring,exp_add];ring
    change (∫x : ℝ,cos (2*π*x)*mix a x u)=_;simp_rw [A];rw [integral_const_mul,heat_transform U,sqrt_div pi_pos.le,show -(2*π)^2/(4*u)=-(π^2/u) by ring,sub_eq_add_neg,exp_add];field_simp [(sqrt_pos.2 pi_pos).ne',(sqrt_pos.2 U).ne'] <;>ring
  rw [J,integral_const_mul,K₁]
  have p : 0<π/a := div_pos pi_pos ha
  have C := integral_comp_mul_left_Ioi' (fun u : ℝ ↦exp (-a^2*u-π^2/u)) 0 p
  simp only [mul_zero,smul_eq_mul] at C
  have D (v : ℝ) : -a^2*(π/a*v)-π^2/(π/a*v)=-(2*π*a/2)*(v+1/v) := by field_simp [pi_ne_zero,ha.ne'] <;>ring
  simp_rw [D] at C;rw [←C];ring
#print axioms transform
end AdS5CFT4.Localization.IIBR4Heat
