import AdS5CFT4.Protected.ContactParameters
import Mathlib.MeasureTheory.Integral.Prod

/-! # Actual regulated half-BPS three-particle inclusive rate

Use a=-epsilon>0 so the physical real-emission soft/collinear integrals
converge. The dimensionally continued phase-space chart of arXiv:1410.8485
(E.3)-(E.5) and the summed BPS matrix element (5.8) are physical inputs.
The denominator is the literal three pair invariant product
x(1-y)(1-x)xy, not an energy-weighted EEC measurement. Compute the
actual absolutely integrable double integral independently.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.InclusiveBPS
open Real Set MeasureTheory Filter
open scoped Topology
abbrev μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

def rawDensity (a : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1^(1+2*a)*(1-z.1)^a*(z.2*(1-z.2))^a/
    (z.1*(1-z.2)*(1-z.1)*(z.1*z.2))

def betaDensity (a b x : ℝ) : ℝ := x^(a-1)*(1-x)^(b-1)

theorem density_pull (a x y : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    rawDensity a (x,y)=betaDensity (2*a) a x*betaDensity a a y := by
  have X : 0<x := hx.1
  have Y : 0<y := hy.1
  have U : 0<1-x := sub_pos.mpr hx.2
  have V : 0<1-y := sub_pos.mpr hy.2
  have C (z b : ℝ) (hz : 0<z) : z^(b-1)*z=z^b := by
    calc
      _ = z^(b-1)*z^(1:ℝ) := by rw [Real.rpow_one]
      _ = z^((b-1)+1) := (Real.rpow_add hz _ _).symm
      _ = _ := by congr 1 <;> ring
  have D : x^(2*a-1)*x*x=x^(1+2*a) := by
    rw [C _ _ X]
    calc
      _ = x^(2*a)*x^(1:ℝ) := by rw [Real.rpow_one]
      _ = x^(2*a+1) := (Real.rpow_add X _ _).symm
      _ = _ := by congr 1 <;> ring
  unfold rawDensity betaDensity
  dsimp only
  rw [Real.mul_rpow Y.le V.le]
  apply (div_eq_iff (by positivity)).2
  calc
    _ = (x^(2*a-1)*x*x)*((1-x)^(a-1)*(1-x))*
          (y^(a-1)*y)*((1-y)^(a-1)*(1-y)) := by
      rw [D,C _ _ U,C _ _ Y,C _ _ V]
      ring
    _ = _ := by ring

theorem beta_mass {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ x,betaDensity a b x ∂μ)=Gamma a*Gamma b/Gamma (a+b) := by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  exact AdS5CFT4.Protected.Witten.Contact.beta_integral ha hb

theorem beta_L1 {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    Integrable (betaDensity a b) μ := by
  apply Integrable.of_integral_ne_zero
  rw [beta_mass ha hb]
  exact (div_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb))
    (Gamma_pos_of_pos (add_pos ha hb))).ne'

theorem density_ae (a : ℝ) :
    rawDensity a =ᵐ[μ.prod μ] (fun z=>betaDensity (2*a) a z.1*betaDensity a a z.2) := by
  have H : ∀ᵐ z : ℝ×ℝ ∂μ.prod μ, z ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact ⟨hx,hy⟩
  filter_upwards [H] with z hz
  exact density_pull a z.1 z.2 hz.1 hz.2

def realIntegral (a : ℝ) := ∫ z,rawDensity a z ∂μ.prod μ

theorem real_phase_L1 {a : ℝ} (ha : 0<a) :
    Integrable (rawDensity a) (μ.prod μ) := by
  apply (Integrable.mul_prod (beta_L1 (by positivity : 0<2*a) ha) (beta_L1 ha ha)).congr
  exact (density_ae a).symm

theorem real_phase_exact {a : ℝ} (ha : 0<a) :
    realIntegral a=Gamma a^3/Gamma (3*a) := by
  rw [realIntegral,integral_congr_ae (density_ae a),integral_prod_mul,
    beta_mass (by positivity : 0<2*a) ha,beta_mass ha ha]
  have E : 2*a+a=3*a := by ring
  have F : a+a=2*a := by ring
  rw [E,F]
  have hn : Gamma (2*a)≠0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hm : Gamma (3*a)≠0 := (Gamma_pos_of_pos (by positivity)).ne'
  field_simp <;> ring

#print axioms real_phase_L1
#print axioms real_phase_exact
end AdS5CFT4.Perturbative.InclusiveBPS
