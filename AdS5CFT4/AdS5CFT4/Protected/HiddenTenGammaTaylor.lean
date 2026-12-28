import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Genuine binomial/Gamma coefficient identity in the hidden
ten-dimensional generating function. The positive-real-part
Gamma strip suffices for all selected Mellin shifts; the complex
series converges for |z|<1, so we are not choosing an arbitrary
formal coefficient sequence. Eq.5.24 of Caron-Huot–Trinh follows
from the actual analytic binomial series and Gamma recursion. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open Complex Filter Finset Polynomial
open scoped Topology

def edgeCoeff(g c:ℂ)(n:ℕ):ℂ:=Gamma (g+n)/(n.factorial:ℂ)*c^n

lemma gamma_rising(g:ℂ)(H:0<g.re)(n:ℕ):
 Gamma (g+n)=Gamma g*(ascPochhammer ℂ n).eval g:=by
 induction n with
 |zero=>simp [ascPochhammer_zero]
 |succ n IH=>
  have N:g+(n:ℂ)≠0:=by
   intro E;have F:=congrArg Complex.re E
   simp at F
   linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [Nat.cast_succ,←add_assoc,Gamma_add_one _ N,IH,ascPochhammer_succ_eval]
  ring

theorem binomial_gamma_pair(g:ℂ)(H:0<g.re)(n:ℕ):
 Gamma g*Ring.choose (g+(n:ℂ)-1) n=Gamma (g+n)/(n.factorial:ℂ):=by
 rw [Ring.choose,show g+(n:ℂ)-1-n+1=g by ring,gamma_rising g H n]
 have P:=Ring.factorial_nsmul_multichoose_eq_ascPochhammer g n
 rw [ascPochhammer_smeval_eq_eval,nsmul_eq_mul] at P
 rw [←P]
 field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

theorem actual_binomial_gamma(g z:ℂ)(H:0<g.re)(Z:‖z‖<1):
 HasSum (fun n:ℕ=>Gamma (g+n)/(n.factorial:ℂ)*z^n) (Gamma g/(1-z)^g):=by
 have B:z∈Metric.eball (0:ℂ) 1:=by
  rw [Metric.mem_eball,edist_zero_right]
  simpa only [ofReal_norm] using (ENNReal.ofReal_lt_one.mpr Z)
 have T:HasSum (fun n:ℕ=>Ring.choose (g+(n:ℂ)-1) n*z^n) (1/(1-z)^g):=by
  have Q:=(Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero g).hasSum_sub B
  simpa only [sub_zero,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using Q
 have R:=T.mul_left (Gamma g)
 rw [mul_one_div] at R
 refine R.congr_fun (fun n=>?_)
 rw [←mul_assoc,binomial_gamma_pair g H]

theorem actual_edge_series(g c x:ℂ)(H:0<g.re)(Z:‖c*x‖<1):
 HasSum (fun n:ℕ=>edgeCoeff g c n*x^n) (Gamma g/(1-c*x)^g):=by
 have R:=actual_binomial_gamma g (c*x) H Z
 refine R.congr_fun (fun n=>?_)
 unfold edgeCoeff
 rw [mul_pow,mul_assoc]

@[simp] lemma edge_zero(g c:ℂ):edgeCoeff g c 0=Gamma g:=by simp [edgeCoeff]
@[simp] lemma edge_one(g c:ℂ):edgeCoeff g c 1=Gamma (g+1)*c:=by simp [edgeCoeff]

#print axioms binomial_gamma_pair
#print axioms actual_edge_series
end AdS5CFT4.Protected.HiddenTen
