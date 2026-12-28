import AdS5CFT4.Protected.TwistTwoCollinearBox
/-! Actual convergent power series of both leading-twist box
components at 0≤z<1. The coefficients are independent measured
radial moments (including the finite logarithmic moment), not
borrowed from a published structure-constant formula. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Real MeasureTheory Set Filter Finset
open AdS5CFT4.Localization.BoxRadial
open scoped Topology

def weight (finite:Bool)(t:ℝ):ℝ:=if finite then -2*log t else 1
def component(finite:Bool)(z:ℝ):ℝ:=∫t,weight finite t/den0 z t ∂μ
def coeff(finite:Bool)(n:ℕ):ℝ:=if finite then 2/((n:ℝ)+1)^2 else 1/((n:ℝ)+1)
def mode(finite:Bool)(z:ℝ)(n:ℕ)(t:ℝ):ℝ:=z^n*(t^n*weight finite t)

lemma mode_int(b:Bool)(z:ℝ)(n:ℕ):Integrable (mode b z n) μ:=by
 cases b
 · have E:mode false z n=(fun t=>z^n*powF n t):=by funext t;simp [mode,weight,powF]
   rw [E]
   exact (int_pow n).const_mul _
 · have E:mode true z n=(fun t=>(z^n*2)*logF n t):=by funext t;unfold mode weight logF;simp;ring
   rw [E]
   exact (int_log n).const_mul _

lemma mode_value(b:Bool)(z:ℝ)(n:ℕ):∫t,mode b z n t ∂μ=z^n*coeff b n:=by
 cases b
 · simp only [mode,weight,Bool.false_eq_true,if_false,mul_one,coeff,integral_const_mul]
   rw [show (∫t:ℝ,t^n ∂μ)=1/((n:ℝ)+1) from pow_value n]
 · have E:mode true z n=(fun t=>(z^n*2)*logF n t):=by funext t;unfold mode weight logF;simp;ring
   rw [E,integral_const_mul,log_value]
   simp [coeff]
   ring

lemma coeff_bounds(b:Bool)(n:ℕ):0≤coeff b n∧coeff b n≤2:=by
 have hn:1≤((n:ℝ)+1):=by linarith [show 0≤(n:ℝ) by positivity]
 cases b <;>simp only [coeff,Bool.false_eq_true,if_false,if_true]
 · constructor
   · positivity
   · apply (div_le_iff₀ (by positivity)).mpr;linarith
 · constructor
   · positivity
   · apply (div_le_iff₀ (by positivity)).mpr;nlinarith

lemma norm_mode_value(b:Bool){z:ℝ}(hz:0≤z)(n:ℕ):
 ∫t,‖mode b z n t‖ ∂μ=z^n*coeff b n:=by
 rw [←mode_value b z n]
 apply integral_congr_ae
 filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
 rw [Real.norm_eq_abs,abs_of_nonneg]
 unfold mode weight
 have H:0≤ -log t:=neg_nonneg.mpr (log_nonpos ht.1.le ht.2.le)
 have t0:0≤t:=ht.1.le
 cases b
 · simp only [if_false,Bool.false_eq_true];positivity
 · simp only [if_true]
   rw [show -2*log t=2*(-log t) by ring]
   positivity

lemma geometric_read(b:Bool){z t:ℝ}(hz:0≤z)(h1:z<1)(ht:t∈Ioo (0:ℝ) 1):
 HasSum (fun n=>mode b z n t) (weight b t/den0 z t):=by
 have H:0≤z*t:=mul_nonneg hz ht.1.le
 have J:z*t<1:=by nlinarith [mul_nonneg hz (sub_nonneg.mpr ht.2.le)]
 have E:=(hasSum_geometric_of_lt_one H J).mul_left (weight b t)
 unfold den0
 convert E using 1
 · funext n
   unfold mode
   rw [mul_pow];ring
 · ring

theorem measured_collinear_series(b:Bool){z:ℝ}(hz:0≤z)(h1:z<1):
 component b z=∑'n:ℕ,z^n*coeff b n:=by
 have M:Summable (fun n:ℕ=>z^n*coeff b n):=by
  apply Summable.of_nonneg_of_le (fun n=>mul_nonneg (pow_nonneg hz _) (coeff_bounds b n).1)
    (fun n=>mul_le_mul_of_nonneg_left (coeff_bounds b n).2 (pow_nonneg hz _))
    ((summable_geometric_of_lt_one hz h1).mul_right 2)
 have E:=hasSum_integral_of_summable_integral_norm (mode_int b z) (M.congr (fun n=>(norm_mode_value b hz n).symm))
 unfold component
 rw [←integral_congr_ae (f:=fun t=>∑'n,mode b z n t) (g:=fun t=>weight b t/den0 z t)
   ((ae_restrict_mem measurableSet_Ioo).mono (fun t ht=>(geometric_read b hz h1 ht).tsum_eq)),←E.tsum_eq]
 simp_rw [mode_value]

theorem actual_two_series{z:ℝ}(hz:0≤z)(h1:z<1):
 colLog z=(∑'n:ℕ,z^n/((n:ℝ)+1))∧
 colConst z=(∑'n:ℕ,2*z^n/((n:ℝ)+1)^2):=by
 have A:=measured_collinear_series false hz h1
 have B:=measured_collinear_series true hz h1
 constructor
 · simpa [component,weight,coeff,colLog,div_eq_mul_inv] using A
 · simpa [component,weight,coeff,colConst,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using B

#print axioms measured_collinear_series
#print axioms actual_two_series
end AdS5CFT4.Protected.HighSpin.FiniteOPE
