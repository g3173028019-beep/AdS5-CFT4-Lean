import AdS5CFT4.Localization.IIBR4Constant
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-! # The actual signed SU(2) DGW theta-lift coefficient
B₂ is specified independently of the localization residue:
9t−30t²+9t³ over (1+t)⁵. The integral has variable sign.
Modularity of this *candidate lattice observable*, not equality with the
full finite-rank gauge observable, follows by isometry and reindexing. -/
open Real UpperHalfPlane Matrix EisensteinSeries MeasureTheory Filter Set
open scoped MatrixGroups UpperHalfPlane Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.DGWLattice
open IIBR4Lattice
def B₂ (t : ℝ) := (9*t-30*t^2+9*t^3)/(1+t)^5
def cell (u : ℝ) := if u=0 then 0 else ∫t in Ioi (0:ℝ),B₂ t*exp (-u*t)
def cost (z : ℍ) (v : Lattice) := π/z.im*‖eisSummand (-1) v z‖^2
def theta (z : ℍ) := 1/4+(1/2)*∑' v,cell (cost z v)
@[fun_prop] theorem mB : Measurable B₂ := by unfold B₂;fun_prop
@[fun_prop] theorem mc : Measurable cell := by
  unfold cell;apply Measurable.ite (by measurability) measurable_const
  apply StronglyMeasurable.measurable;apply StronglyMeasurable.integral_prod_right;apply Measurable.stronglyMeasurable;unfold Function.uncurry;fun_prop

theorem inversion {t : ℝ} (ht : 0<t) : B₂ t=B₂ (1/t)/t := by
  unfold B₂;have d : 0<1+t := by positivity
  field_simp [ht.ne',d.ne',(show t+1≠0 by positivity)] <;>ring
theorem kernel_bound {t : ℝ} (ht : 0≤t) : |B₂ t|≤48*t := by
  unfold B₂;rw [abs_div,abs_of_pos (by positivity : 0<(1+t)^5)]
  apply (div_le_iff₀ (by positivity)).2;rw [abs_le];constructor <;>apply sub_nonneg.mp <;>ring_nf <;>positivity

theorem igamma {u : ℝ} (hu : 0<u) : (∫t in Ioi (0:ℝ),t*exp (-u*t))=1/u^2 := by
  have E := integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) hu
  norm_num [Gamma_nat_eq_factorial,neg_mul] at E;simpa [neg_mul] using E
theorem gamma_i {u : ℝ} (hu : 0<u) : IntegrableOn (fun t ↦t*exp (-u*t)) (Ioi (0:ℝ)) := by
  apply Integrable.of_integral_ne_zero;rw [igamma hu];positivity
theorem meas_i {u : ℝ} (hu : 0<u) : IntegrableOn (fun t ↦B₂ t*exp (-u*t)) (Ioi (0:ℝ)) := by
  apply ((gamma_i hu).const_mul 48).mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)];exact (mul_le_mul_of_nonneg_right (kernel_bound ht.out.le) (exp_pos _).le).trans_eq (by ring)
theorem bound {u : ℝ} (hu : 0≤u) : |cell u|≤48/u^2 := by
  rcases hu.eq_or_lt with E|U
  · subst u;simp [cell]
  · rw [cell,if_neg U.ne'];apply (abs_integral_le_integral_abs).trans
    calc
      _ ≤ ∫t in Ioi (0:ℝ),48*(t*exp (-u*t)) := by
        apply integral_mono_ae (meas_i U).abs ((gamma_i U).const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [abs_mul,abs_of_pos (exp_pos _)];exact (mul_le_mul_of_nonneg_right (kernel_bound ht.out.le) (exp_pos _).le).trans_eq (by ring)
      _ = _ := by rw [integral_const_mul,igamma U];ring

theorem cost_pos (z : ℍ) (v : Lattice) : 0≤cost z v := by unfold cost;have := z.im_pos;positivity
theorem cov (g : SL(2,ℤ)) (z : ℍ) (v : Lattice) : cost (g•z) v=cost z (reindex g v) := by
  have d := norm_pos_iff.2 (denom_ne_zero g z)
  unfold cost;rw [ModularGroup.im_smul_eq_div_normSq,eisSummand_SL2_apply,norm_mul,norm_zpow,←Complex.sq_norm]
  change _=π/z.im*‖eisSummand (-1) (v ᵥ* g) z‖^2
  norm_num;field_simp [d.ne',z.im_pos.ne'] <;>ring

theorem absolute (z : ℍ) : Summable (fun v ↦ |cell (cost z v)|) := by
  have H := (summable_norm_eisSummand (k:=4) (by decide) z).mul_left (48*z.im^2/π^2)
  apply H.of_nonneg_of_le (fun _ ↦abs_nonneg _);intro v
  apply (bound (cost_pos z v)).trans_eq;unfold cost eisSummand
  simp only [norm_zpow];norm_num
  by_cases h : ‖(v 0:ℂ)*(z:ℂ)+v 1‖=0
  · simp [h]
  · field_simp [h,z.im_pos.ne',pi_ne_zero] <;>ring

theorem modular (g : SL(2,ℤ)) (z : ℍ) : theta (g•z)=theta z := by
  unfold theta;simp_rw [cov];congr 2;exact (reindex g).tsum_eq (fun v ↦cell (cost z v))

#print axioms absolute
#print axioms modular
end AdS5CFT4.Localization.DGWLattice
