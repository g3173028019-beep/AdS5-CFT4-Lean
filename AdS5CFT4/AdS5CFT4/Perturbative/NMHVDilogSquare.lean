import AdS5CFT4.Perturbative.NMHVDilogIntegral
import Mathlib.MeasureTheory.Integral.Prod
/-! # Actual positive two-parameter dilogarithm integral.
On the open Feynman parameter square, x/(1-xst) has a literal
nonnegative geometric expansion. Product Haar integration of each
mode and the same summable moments prove the full absolutely
convergent square integral equals the logarithmic period, including
x=1. This is a finite elementary period, not the full infrared
subtraction and sum of SYM loop graphs. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NMHV.Dilog
open Real Set MeasureTheory Filter
open scoped Interval
abbrev unitμ:Measure ℝ:=volume.restrict (Ioo 0 1)
def squareKernel (x:ℝ) (p:ℝ×ℝ):ℝ:=x/(1-x*p.1*p.2)
def squareMode (x:ℝ) (n:ℕ) (p:ℝ×ℝ):ℝ:=x^(n+1)*(p.1^n*p.2^n)
theorem unit_power_int (n:ℕ):Integrable (fun s:ℝ=>s^n) unitμ:=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num:0≤(1:ℝ))).mp
    ((continuous_id.pow n).intervalIntegrable 0 1)
theorem unit_power (n:ℕ):(∫s:ℝ,s^n ∂unitμ)=1/k n:=by
  change (∫s in Ioo (0:ℝ) 1,s^n)=_
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ)),integral_pow]
  simp [k]
theorem squareMode_int (x:ℝ) (n:ℕ):Integrable (squareMode x n) (unitμ.prod unitμ):=
  ((unit_power_int n).mul_prod (unit_power_int n)).const_mul _
theorem squareMode_integral (x:ℝ) (n:ℕ):(∫p,squareMode x n p ∂(unitμ.prod unitμ))=moment x n:=by
  unfold squareMode moment
  rw [integral_const_mul]
  have E:=integral_prod_mul (μ:=unitμ) (ν:=unitμ) (fun s:ℝ=>s^n) (fun s:ℝ=>s^n)
  rw [E,unit_power]
  field_simp [(k_pos n).ne']
theorem ae_square:∀ᵐ p ∂unitμ.prod unitμ,p∈Ioo (0:ℝ) 1×ˢIoo (0:ℝ) 1:=by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with s S
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with t T
  exact ⟨S,T⟩
theorem squareMode_norm {x:ℝ} (X:0≤x) (n:ℕ):(∫p,‖squareMode x n p‖ ∂(unitμ.prod unitμ))=moment x n:=by
  rw [←squareMode_integral]
  apply integral_congr_ae
  filter_upwards [ae_square] with p P
  exact Real.norm_of_nonneg (by unfold squareMode;positivity [P.1.1.le,P.2.1.le])
theorem square_modes {x:ℝ} (A:0≤x) (B:x≤1) {p:ℝ×ℝ}
    (P:p∈Ioo (0:ℝ) 1×ˢIoo (0:ℝ) 1):
    HasSum (fun n=>squareMode x n p) (squareKernel x p):=by
  have E:0≤x*p.1*p.2:=by positivity [P.1.1.le,P.2.1.le]
  have F:x*p.1*p.2<1:=by
    calc
      _≤1*p.1*p.2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right B P.1.1.le) P.2.1.le
      _=p.1*p.2:=by ring
      _<1*p.2:=mul_lt_mul_of_pos_right P.1.2 P.2.1
      _<1:=by simpa using P.2.2
  have H:=(hasSum_geometric_of_lt_one E F).mul_left x
  have Q:(fun n:ℕ=>x*(x*p.1*p.2)^n)=(fun n=>squareMode x n p):=by
    funext n
    simp [squareMode,pow_succ,mul_pow]
    ring
  rw [Q] at H
  simpa [squareKernel,div_eq_mul_inv] using H
theorem actual_square_period {x:ℝ} (A:0≤x) (B:x≤1):
    (∫p,squareKernel x p ∂(unitμ.prod unitμ))=D x:=by
  rw [D_series A B]
  calc
    _=∫p,∑'n,squareMode x n p ∂(unitμ.prod unitμ):=by
      apply integral_congr_ae
      filter_upwards [ae_square] with p P
      exact (square_modes A B P).tsum_eq.symm
    _=∑'n,∫p,squareMode x n p ∂(unitμ.prod unitμ):=
      (integral_tsum_of_summable_integral_norm (squareMode_int x)
        (by simpa only [squareMode_norm A] using moment_summable A B)).symm
    _=_:=by simp only [squareMode_integral]
theorem D_positive {x:ℝ} (A:0<x) (B:x≤1):0<D x:=by
  rw [D_series A.le B]
  refine Summable.tsum_pos (moment_summable A.le B) (fun n=>by unfold moment;positivity) 0 ?_
  unfold moment k
  positivity
theorem actual_square_L1 {x:ℝ} (A:0≤x) (B:x≤1):Integrable (squareKernel x) (unitμ.prod unitμ):=by
  rcases eq_or_lt_of_le A with E|E
  · subst x
    have F:squareKernel 0=(0:ℝ×ℝ→ℝ):=by funext p;simp [squareKernel]
    rw [F]
    exact integrable_zero (ℝ×ℝ) ℝ _
  · by_contra H
    exact (D_positive E B).ne' ((actual_square_period A B).symm.trans (integral_undef H))
theorem actual_square_iterated {x:ℝ} (A:0≤x) (B:x≤1):
    (∫s:ℝ,∫t:ℝ,x/(1-x*s*t) ∂unitμ ∂unitμ)=D x:=by
  rw [←actual_square_period A B]
  exact (integral_prod _ (actual_square_L1 A B)).symm
end AdS5CFT4.Perturbative.NMHV.Dilog
#print axioms AdS5CFT4.Perturbative.NMHV.Dilog.actual_square_period
#print axioms AdS5CFT4.Perturbative.NMHV.Dilog.actual_square_L1
