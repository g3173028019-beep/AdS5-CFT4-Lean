import AdS5CFT4.Localization.IIBR4Lattice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Tree and genus-one R⁴ coefficients from the positive IIB modular lattice
The axion constant term is an actual average over a period. There is no
termwise perturbative ansatz: unfolding the horizontal lattice and an
absolutely justified sum-integral exchange gives both powers of Im τ. -/
open Real MeasureTheory Set Filter Function
open scoped Topology UpperHalfPlane
noncomputable section
namespace AdS5CFT4.Localization.IIBR4Constant
open IIBR4Lattice

abbrev unit : Measure ℝ := volume.restrict (Ioc 0 1)
def periodize (a t : ℝ) := ∑' d : ℤ,weight a (t+d)
def line (y : ℝ) (c : ℤ) (x : ℝ) := y*sqrt y*periodize (c*y) (c*x)
def zeta (k : ℕ) := ∑' n : ℕ+,1/(n:ℝ)^k

theorem wpos (a t : ℝ) : 0≤weight a t := by unfold weight;positivity
theorem wsign (a t : ℝ) : weight (-a) t=weight a t := by simp [weight]
theorem period (a : ℝ) : Periodic (periodize a) 1 := by
  intro t;unfold periodize
  have H := (Equiv.addRight (1:ℤ)).tsum_eq (fun d : ℤ ↦weight a (t+d))
  convert H using 1;apply tsum_congr;intro d;congr 1;change t+1+(d:ℝ)=t+((d+1:ℤ):ℝ);push_cast;ring

theorem one_row {a : ℝ} (ha : 0<a) : ∫ t in (0:ℝ)..1,periodize a t=2/a^2 := by
  have I (d : ℤ) : Integrable (fun t : ℝ ↦weight a (t+d)) unit :=
    ((integrable_weight ha).comp_add_right (d:ℝ)).integrableOn
  have S := (integrable_weight ha).hasSum_intervalIntegral_comp_add_int
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at S ⊢
  have A : Summable (fun d : ℤ ↦ ∫ t,‖weight a (t+d)‖ ∂unit) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (wpos _ _)] using S.summable
  rw [←zero_transform ha,←S.tsum_eq];exact (integral_tsum_of_summable_integral_norm I A).symm

theorem row_int {a : ℝ} (h : a≠0) : ∫ t in (0:ℝ)..1,periodize a t=2/a^2 := by
  rcases lt_or_gt_of_ne h with H|H
  · have Eq : periodize a=periodize (-a) := by funext t;unfold periodize;simp_rw [wsign]
    simpa [Eq] using one_row (neg_pos.2 H)
  · exact one_row H

theorem line_int {y : ℝ} (h : 0<y) {c : ℤ} (hc : c≠0) : ∫ t in (0:ℝ)..1,line y c t=2/(sqrt y*(c:ℝ)^2) := by
  have C : (c:ℝ)≠0 := by exact_mod_cast hc
  have A : (c:ℝ)*y≠0 := mul_ne_zero C h.ne'
  have I : IntervalIntegrable (periodize (c*y)) volume 0 1 := by
    by_contra bad;have F := intervalIntegral.integral_undef bad;rw [row_int A] at F;exact (div_ne_zero (by norm_num) (pow_ne_zero 2 A)) F
  have T := (period (c*y)).intervalIntegral_add_zsmul_eq c 0 ((period (c*y)).intervalIntegrable₀ one_ne_zero I)
  simp only [zero_add,zsmul_eq_mul,mul_one] at T
  unfold line;rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ C];simp only [mul_zero,mul_one,smul_eq_mul]
  rw [T,row_int A];field_simp [C,h.ne',(sqrt_pos.2 h).ne'];nlinarith [sq_sqrt h.le]

theorem split (x y : ℝ) (h : 0<y) : E (point x y h)=∑' c : ℤ,line y c x := by
  let z := point x y h
  have H : Summable (fun v : ℤ×ℤ ↦ term z ![v.1,v.2]) := by
    refine (finTwoArrowEquiv ℤ).summable_iff.mp ((absolute z).congr (fun v ↦?_));simp [show ![v 0,v 1]=v from List.ofFn_inj.mp rfl]
  unfold E;rw [←(finTwoArrowEquiv ℤ).symm.tsum_eq,finTwoArrowEquiv_symm_apply,H.tsum_prod]
  apply tsum_congr;intro c;unfold line periodize;rw [←tsum_mul_left];apply tsum_congr;intro d;exact row h x c d

theorem int_spectrum (k : ℕ) (hk : 1<k) : Summable (fun d : ℤ ↦ 1/|(d:ℝ)|^k) := by
  have H := Real.summable_abs_int_rpow (b:=(k:ℝ)) (by exact_mod_cast hk)
  exact H.congr (fun d ↦ by rw [Real.rpow_neg (abs_nonneg _),Real.rpow_natCast,one_div])

theorem dirichlet (k : ℕ) (hk : 1<k) : (∑' d : ℤ,1/|(d:ℝ)|^k)=2*zeta k := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun n ↦by simp) (int_spectrum k hk)]
  have n : k≠0 := by omega
  simp [zeta,n,abs_of_nonneg]

theorem c0 (y x : ℝ) : line y 0 x=y*sqrt y*(2*zeta 3) := by
  unfold line periodize;simp only [Int.cast_zero,zero_mul,zero_add];rw [←dirichlet 3 (by decide)];apply congrArg (fun u : ℝ ↦y*sqrt y*u);apply tsum_congr;intro d
  simp only [weight,zero_pow (by decide : 2≠0),add_zero,Real.sqrt_sq_eq_abs];rw [show (d:ℝ)^2=|(d:ℝ)|^2 by simp];ring

private theorem mline (y : ℝ) (c : ℤ) : Measurable (line y c) := by unfold line periodize weight;fun_prop

theorem constant {y : ℝ} (h : 0<y) : (∫ t in (0:ℝ)..1,E (point t y h))=
    2*zeta 3*y*sqrt y+4*zeta 2/sqrt y := by
  let w : ℤ→ℝ := fun c ↦ if c=0 then y*sqrt y*(2*zeta 3) else 2/sqrt y*(1/|(c:ℝ)|^2)
  have L (c : ℤ) : (∫ t,line y c t ∂unit)=w c := by
    rw [←intervalIntegral.integral_of_le zero_le_one];by_cases hc : c=0
    · subst c;simp [c0,w]
    · rw [line_int h hc];simp [w,hc];ring
  have I (c : ℤ) : Integrable (line y c) unit := by
    by_cases hc : c=0
    · subst c;simpa only [show line y 0=fun _ ↦ y*sqrt y*(2*zeta 3) from funext (c0 y)] using (integrable_const (μ:=unit) (y*sqrt y*(2*zeta 3)))
    · by_contra bad;have F := L c;rw [integral_undef bad] at F;have C : (c:ℝ)≠0 := by exact_mod_cast hc
      simp [w,hc,ne_of_gt (sqrt_pos.2 h),C] at F
  have W : HasSum w (y*sqrt y*(2*zeta 3)+(2/sqrt y)*(2*zeta 2)) := by
    have D := (int_spectrum 2 (by decide)).hasSum;rw [dirichlet 2 (by decide)] at D
    have T := (hasSum_ite_eq (0:ℤ) (y*sqrt y*(2*zeta 3))).add (D.mul_left (2/sqrt y))
    convert T using 1;funext c;by_cases hc : c=0 <;>simp [w,hc]
  have N (c : ℤ) (t : ℝ) : 0≤line y c t := mul_nonneg (by positivity) (tsum_nonneg (fun _ ↦wpos _ _))
  have absW : Summable (fun c : ℤ ↦∫ t,‖line y c t‖ ∂unit) := by simp_rw [Real.norm_eq_abs,abs_of_nonneg (N _ _),L];exact W.summable
  simp_rw [split _ _ h];rw [intervalIntegral.integral_of_le zero_le_one,←integral_tsum_of_summable_integral_norm I absW];simp_rw [L];rw [W.tsum_eq];ring
#print axioms constant
end AdS5CFT4.Localization.IIBR4Constant
