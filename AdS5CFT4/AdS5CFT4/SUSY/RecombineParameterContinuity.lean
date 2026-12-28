import AdS5CFT4.SUSY.PositiveGaussKernels
import Mathlib.Analysis.Normed.Group.Tannery

/-! Parameter convergence of the actual equal-external-weight
Gauss seed on a separated positive real cross-ratio patch.
The domination follows from the already measured monotonicity
of the genuine recurrence, not a formal termwise limit. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveBlock
open Filter
open scoped Topology

lemma coeff_mono_param{L H:ℝ}(hL:0<L)(lh:L≤H)(n:ℕ):
 coeff L n≤coeff H n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   simp only [coeff]
   exact mul_le_mul (step_mono hL lh n) ih (coeff_pos hL n).le
      (step_pos (hL.trans_le lh) n).le

lemma step_cont_param{h:ℝ}(hh:0<h)(n:ℕ):
 ContinuousAt (fun t:ℝ=>step t n) h:=by
 have A:ContinuousAt (fun t:ℝ=>(t+n)^2) h:=by fun_prop
 have B:ContinuousAt (fun t:ℝ=>(n+1:ℝ)*(2*t+n)) h:=by fun_prop
 exact A.div B (by positivity)

lemma coeff_cont_param{h:ℝ}(hh:0<h)(n:ℕ):
 ContinuousAt (fun t:ℝ=>coeff t n) h:=by
 induction n with
 | zero=>simpa only [coeff] using (continuousAt_const:ContinuousAt (fun _:ℝ=>(1:ℝ)) h)
 | succ n ih=>
  simp only [coeff]
  exact (step_cont_param hh n).mul ih

theorem series_cont_param{h x:ℝ}(hh:0<h)(hx:0≤x)(h1:x<1):
 ContinuousAt (fun t:ℝ=>series t x) h:=by
 change Tendsto (fun t:ℝ=>∑' n:ℕ,x^n*coeff t n) (𝓝 h) (𝓝 (∑' n:ℕ,x^n*coeff h n))
 apply tendsto_tsum_of_dominated_convergence (bound:=fun n:ℕ=>x^n*coeff (h+1) n)
 · exact (real_sum (by linarith :0<h+1) hx h1).summable
 · intro n
   exact ((coeff_cont_param hh n).const_mul (x^n)).tendsto
 · filter_upwards [Ioo_mem_nhds hh (by linarith :h<h+1)] with t ht n
   rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hx n) (coeff_pos ht.1 n).le)]
   exact mul_le_mul_of_nonneg_left (coeff_mono_param ht.1 ht.2.le n) (pow_nonneg hx n)

def realSeed(h x:ℝ):ℝ:=x^h*series h x

theorem seed_cont_param{h x:ℝ}(hh:0<h)(hx:0<x)(h1:x<1):
 ContinuousAt (fun t:ℝ=>realSeed t x) h:=
 (Real.continuousAt_const_rpow hx.ne').mul (series_cont_param hh hx.le h1)

#print axioms coeff_mono_param
#print axioms series_cont_param
#print axioms seed_cont_param
end AdS5CFT4.SUSY.PositiveBlock
