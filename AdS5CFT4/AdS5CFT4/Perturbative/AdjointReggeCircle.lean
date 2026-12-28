import AdS5CFT4.Perturbative.AdjointReggeDiskLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Genuine angular normalized integration for all integer frequencies.
The actual log and squared log can be integrated term by term under
absolute bounds; no formal extraction of Fourier coefficients. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointRegge
open Real MeasureTheory Set
open scoped Interval

def circleMeasure:Measure ℝ:=volume.restrict (Ioc 0 (2*π))
instance : IsFiniteMeasure circleMeasure:=Real.isFiniteMeasure_restrict_Ioc _ _
def avg(f:ℝ→ℝ):ℝ:=1/(2*π)*∫θ,f θ ∂circleMeasure
def cw(k:ℤ)(θ:ℝ):ℝ:=cos ((k:ℝ)*θ)

theorem circle_cont {f:ℝ→ℝ}(C:Continuous f):Integrable f circleMeasure:=
    (C.intervalIntegrable 0 (2*π)).1
theorem circle_one:(∫θ:ℝ,(1:ℝ) ∂circleMeasure)=2*π:=by
  rw [circleMeasure,←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  simp
theorem cw_int(k:ℤ):(∫θ,cw k θ ∂circleMeasure)=if k=0 then 2*π else 0:=by
  rw [circleMeasure,←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  by_cases K:k=0
  · simp [K,cw]
  · rw [if_neg K];unfold cw
    rw [intervalIntegral.integral_comp_mul_left _ (Int.cast_ne_zero.mpr K),integral_cos]
    have H:sin ((k:ℝ)*(2*π))=0:=by
      rw [show (k:ℝ)*(2*π)=((2*k:ℤ):ℝ)*π by push_cast;ring,sin_int_mul_pi]
    simp [H]
theorem cw_product_int(a b:ℤ):
    (∫θ,cw a θ*cw b θ ∂circleMeasure)=
      ((if a=b then 2*π else 0)+(if a+b=0 then 2*π else 0))/2:=by
  have E:(fun θ=>cw a θ*cw b θ)=fun θ=>1/2*(cw (a-b) θ+cw (a+b) θ):=by
    funext θ;unfold cw;push_cast
    rw [sub_mul,add_mul,←two_mul_cos_mul_cos];ring
  rw [E,integral_const_mul,integral_add (circle_cont (by unfold cw;fun_prop))
    (circle_cont (by unfold cw;fun_prop)),cw_int,cw_int]
  simp only [sub_eq_zero]
  ring

theorem avg_series {ι:Type*}[Countable ι] (F:ι→ℝ→ℝ)(f:ℝ→ℝ)(b:ι→ℝ)
    (C:∀n,Continuous (F n))(B:∀n θ,|F n θ|≤b n)(S:Summable b)
    (H:∀θ,HasSum (fun n=>F n θ) (f θ)):
    HasSum (fun n=>avg (F n)) (avg f):=by
  have I(n:ι):Integrable (F n) circleMeasure:=circle_cont (C n)
  have U:Summable (fun n=>∫θ,‖F n θ‖ ∂circleMeasure):=by
    apply Summable.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ (S.mul_right (2*π))
    intro n
    rw [←circle_one,←integral_const_mul]
    apply integral_mono (I n).norm (circle_cont continuous_const)
    intro θ
    simpa [Real.norm_eq_abs] using B n θ
  have M:=hasSum_integral_of_summable_integral_norm I U
  simp_rw [(H _).tsum_eq] at M
  exact M.mul_left (1/(2*π))

theorem actual_mode_sq_period(r:ℝ)(i j:ℕ):
    avg (fun θ=>mode r i θ*mode r j θ)=if i=j then (coeff r i)^2/2 else 0:=by
  unfold avg
  have E:(fun θ=>mode r i θ*mode r j θ)=fun θ=>
      (coeff r i*coeff r j)*(cw (i+1) θ*cw (j+1) θ):=by
    funext θ;unfold mode cw;push_cast;ring
  rw [E,integral_const_mul,cw_product_int]
  by_cases H:i=j
  · subst j
    have T:((i:ℤ)+1)+((i:ℤ)+1)≠0:=by omega
    simp [T]
    field_simp
  · have K:((i:ℤ)+1)≠((j:ℤ)+1):=by omega
    have L:((i:ℤ)+1)+((j:ℤ)+1)≠0:=by omega
    simp [H,K,L]

theorem actual_mode_mean(r:ℝ)(n:ℕ):avg (mode r n)=0:=by
  unfold avg
  have E:mode r n=fun θ=>coeff r n*cw (n+1) θ:=by
    funext θ;unfold mode cw;push_cast;rfl
  rw [E,integral_const_mul,cw_int]
  have T:((n:ℤ)+1)≠0:=by omega
  simp [T]

theorem actual_log_mean {r:ℝ}(R:0≤r)(H:r<1):avg (diskLog r)=0:=by
  have S:=avg_series (fun n θ=>2*mode r n θ) (diskLog r) (fun n=>2*|coeff r n|)
    (fun n=>by unfold mode;fun_prop)
    (fun n θ=>by rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))];exact mul_le_mul_of_nonneg_left (mode_bound r n θ) (by norm_num))
    ((coeff_abs R H).mul_left 2) (actual_log_fourier R H)
  have E(n:ℕ):avg (fun θ=>2*mode r n θ)=0:=by
    unfold avg;rw [integral_const_mul,show 1/(2*π)*(2*∫θ,mode r n θ ∂circleMeasure)=2*avg (mode r n) by unfold avg;ring,
      actual_mode_mean,mul_zero]
  simp_rw [E] at S
  exact S.unique (hasSum_zero)

#print axioms actual_log_mean
#print axioms actual_mode_sq_period
end AdS5CFT4.Perturbative.AdjointRegge
