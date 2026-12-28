import Mathlib.NumberTheory.ModularForms.EisensteinSeries.IsBoundedAtImInfty
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
/-! # Nonholomorphic IIB R⁴ lattice coefficient, not tied to rank two
The protected ten-dimensional R⁴ interaction motivates E_{3/2}; its
identification with the effective-action coupling is physical input.
Absolute convergence and full modular covariance below are mathematics
of the original unprimitive integer lattice, not an axiom of S-duality.
The origin is zero with the totalized reciprocal convention. -/
open Real UpperHalfPlane Matrix EisensteinSeries MeasureTheory Filter Set
open scoped MatrixGroups UpperHalfPlane Topology
noncomputable section
namespace AdS5CFT4.Localization.IIBR4Lattice

abbrev Lattice := Fin 2→ℤ
def term (z : ℍ) (v : Lattice) := z.im*sqrt z.im*‖eisSummand 3 v z‖
def E (z : ℍ) := ∑' v,term z v

theorem absolute (z : ℍ) : Summable (term z) := (summable_norm_eisSummand (k:=3) (by decide) z).mul_left _

theorem explicit (z : ℍ) (v : Lattice) : term z v=z.im*sqrt z.im/‖(v 0:ℂ)*z+v 1‖^3 := by
  unfold term eisSummand;rw [norm_zpow];norm_num [_root_.zpow_neg,div_eq_mul_inv]

@[simp] theorem origin (z : ℍ) : term z 0=0 := by rw [explicit];simp

set_option backward.isDefEq.respectTransparency false in
def reindex (A : SL(2,ℤ)) : Lattice ≃ Lattice where
  toFun v := v ᵥ* A
  invFun v := v ᵥ* (A⁻¹ : SL(2,ℤ))
  left_inv v := by change (v ᵥ* (A:Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* ↑A⁻¹=v;rw [vecMul_vecMul,←Matrix.SpecialLinearGroup.coe_mul A A⁻¹,mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one,vecMul_one]
  right_inv v := by change (v ᵥ* ((A⁻¹:SL(2,ℤ)):Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* ↑A=v;rw [vecMul_vecMul,←Matrix.SpecialLinearGroup.coe_mul A⁻¹ A,inv_mul_cancel,Matrix.SpecialLinearGroup.coe_one,vecMul_one]

theorem transport (A : SL(2,ℤ)) (z : ℍ) (v : Lattice) : term (A • z) v=term z (reindex A v) := by
  have p : 0<‖denom A z‖ := norm_pos_iff.mpr (denom_ne_zero _ z)
  unfold term;rw [ModularGroup.im_smul_eq_div_normSq,eisSummand_SL2_apply,norm_mul,norm_zpow,←Complex.sq_norm]
  rw [sqrt_div z.im_pos.le,Real.sqrt_sq p.le];norm_num;change _=z.im*sqrt z.im*‖eisSummand 3 (v ᵥ* A) z‖
  field_simp [p.ne'] <;>ring

/-- SL(2,ℤ), not only the axion translation or its two generators. -/
theorem modular (A : SL(2,ℤ)) (z : ℍ) : E (A • z)=E z := by
  unfold E;simp_rw [transport A z];exact (reindex A).tsum_eq (term z)

def point (x y : ℝ) (h : 0<y) : ℍ := ⟨⟨x,y⟩,h⟩
def weight (y t : ℝ) := 1/((t^2+y^2)*sqrt (t^2+y^2))

theorem row {y : ℝ} (h : 0<y) (x : ℝ) (c d : ℤ) :
    term (point x y h) ![c,d]=y*sqrt y*weight (c*y) (c*x+d) := by
  rw [explicit];change y*sqrt y/‖(c:ℂ)*(⟨x,y⟩:ℂ)+d‖^3=_
  have S : ‖(c:ℂ)*(⟨x,y⟩:ℂ)+d‖=sqrt (((c:ℝ)*x+d)^2+((c:ℝ)*y)^2) := by
    rw [Complex.norm_def,Complex.normSq_apply];simp [sq] <;>ring
  rw [S,pow_succ,sq_sqrt (by positivity)];unfold weight;ring

theorem integrable_weight {y : ℝ} (hy : 0<y) : Integrable (weight y) := by
  have W := (integrable_inv_one_add_mul_sq (inv_ne_zero hy.ne')).const_mul (1/y^3)
  apply W.mono' (by apply Measurable.aestronglyMeasurable;unfold weight;fun_prop)
  filter_upwards with t;unfold weight
  have R : y≤sqrt (t^2+y^2) := by exact (Real.le_sqrt hy.le (by positivity)).2 (by nlinarith only [sq_nonneg t])
  rw [norm_eq_abs,abs_of_nonneg (by positivity)]
  calc 1/((t^2+y^2)*sqrt (t^2+y^2)) ≤ 1/((t^2+y^2)*y) := by gcongr
       _ = _ := by field_simp [hy.ne'] <;>ring

/-- Real-line zero-frequency radial transform, derived by FTC. -/
theorem zero_transform {y : ℝ} (hy : 0<y) : (∫ t : ℝ,weight y t)=2/y^2 := by
  have P (t : ℝ) : 0<t^2+y^2 := by positivity
  let v := fun t : ℝ ↦ t/sqrt (t^2+y^2)/y^2
  have D (t : ℝ) : HasDerivAt v (weight y t) t := by
    have B : HasDerivAt (fun x : ℝ ↦x^2+y^2) (2*t) t := by convert (((hasDerivAt_id' t).pow 2).add_const (y^2)) using 1;simp
    have S := (Real.hasDerivAt_sqrt (P t).ne').comp t B
    apply (((hasDerivAt_id' t).div S (sqrt_pos.2 (P t)).ne').div_const (y^2)).congr_deriv
    unfold weight;simp only [Function.comp_apply,Pi.pow_apply];field_simp [(sqrt_pos.2 (P t)).ne',hy.ne',(P t).ne'];rw [sq_sqrt (P t).le] <;>ring
  have T : Tendsto v atTop (𝓝 (1/y^2)) := by
    have Z : Tendsto (fun t : ℝ ↦ y/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have H : Tendsto (fun t : ℝ ↦1/sqrt (1+(y/t)^2)) atTop (𝓝 1) := by
      convert tendsto_const_nhds.div ((tendsto_const_nhds.add (Z.pow 2)).sqrt) (by norm_num : sqrt (1+0^2:ℝ)≠0) using 1 <;>norm_num
    apply ((H.div_const (y^2)).congr' _)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht;unfold v
    have J : 1+(y/t)^2=(t^2+y^2)/t^2 := by field_simp [ht.ne'] <;>ring
    rw [J,sqrt_div (P t).le,Real.sqrt_sq ht.le];field_simp [ht.ne',(sqrt_pos.2 (P t)).ne']
  have U : Tendsto v atBot (𝓝 (-(1/y^2))) := by
    have F := T.comp tendsto_neg_atBot_atTop;convert F.neg using 1;funext x;dsimp [v];rw [neg_sq];ring
  have V := integral_of_hasDerivAt_of_tendsto D (integrable_weight hy) U T
  convert V using 1;ring
#print axioms modular
#print axioms zero_transform
end AdS5CFT4.Localization.IIBR4Lattice
