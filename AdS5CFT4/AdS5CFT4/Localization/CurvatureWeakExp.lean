import AdS5CFT4.Localization.CurvatureWeakJetAnalysis
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! True entire exponential Taylor remainder, uniformly on compact
subsets. The coefficient jets used by the author TS expansion
therefore have an actual continuous error, not only formal powers. -/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureWeakJet

def expTail(z:ℂ):ℂ:=∑'n:ℕ,z^n/(n+3).factorial
lemma expTail_bound(n:ℕ)(z:ℂ)(R:ℝ)(H:‖z‖≤R):
    ‖z^n/((n+3).factorial:ℂ)‖≤R^n/n.factorial:=by
  rw [norm_div,norm_pow,Complex.norm_natCast]
  have P:0≤R:=(norm_nonneg _).trans H
  have Q:((n.factorial:ℕ):ℝ)≤((n+3).factorial:ℝ):=by
    exact_mod_cast Nat.factorial_le (by omega : n≤n+3)
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) H _) (by positivity)).trans
    (div_le_div_of_nonneg_left (pow_nonneg P _) (by positivity) Q)
lemma expTail_cont:Continuous expTail:=by
  rw [continuous_iff_continuousAt]
  intro z
  let R:ℝ:=‖z‖+1
  have M:expTail=fun z:ℂ=>∑'n:ℕ,z^n/((n+3).factorial:ℂ):=rfl
  have H:ContinuousOn expTail {z:ℂ|‖z‖≤R}:=by
    rw [M]
    exact continuousOn_tsum (fun n=>(show Continuous (fun z:ℂ=>z^n/((n+3).factorial:ℂ)) by fun_prop).continuousOn)
      (Real.summable_pow_div_factorial R) (fun n z Z=>expTail_bound n z R Z)
  have Z:z∈{w:ℂ|‖w‖≤R}:=by change ‖z‖≤R;unfold R;linarith
  have N:{w:ℂ|‖w‖<R}∈𝓝 z:=(isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖z‖<R by unfold R;linarith)
  exact (H z Z).continuousAt (mem_of_superset N (fun w W=>show ‖w‖≤R from W.le))
theorem actual_exp(z:ℂ):Complex.exp z=1+z+z^2/2+z^3*expTail z:=by
  have H:Summable (fun n:ℕ=>z^n/n.factorial):=NormedSpace.expSeries_div_summable z
  have E:=H.sum_add_tsum_nat_add 3
  rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
  dsimp only
  rw [←E]
  norm_num [Finset.sum_range_succ]
  unfold expTail
  rw [←tsum_mul_left]
  have A:(∑'n:ℕ,z^(n+3)/((n+3).factorial:ℂ))=
    ∑'n:ℕ,z^3*(z^n/((n+3).factorial:ℂ)):=by
    apply tsum_congr
    intro n
    rw [pow_add]
    ring
  rw [A]
def expExpansion(r:ℝ)(a:Point→ℂ)(A:Continuous a):
    Expansion r (fun g p=>Complex.exp ((g:ℂ)*a p))
      (fun _=>1) a (fun p=>a p^2/2) where
  rem:=fun g p=>(g:ℂ)*a p^3*expTail ((g:ℂ)*a p)
  identity:=by
    intro g G p
    rw [actual_exp]
    ring
  a_cont:=continuous_const
  b_cont:=A
  c_cont:=(A.pow 2).div_const 2
  rem_cont:=by
    have G:Continuous (fun p:T=>(p.1:ℂ)):=Complex.continuous_ofReal.comp continuous_fst
    have C:Continuous (fun p:T=>a p.2):=A.comp continuous_snd
    exact ((G.mul (C.pow 3)).mul (expTail_cont.comp (G.mul C))).continuousOn
  rem_zero:=by intro p;simp

#print axioms actual_exp
#print axioms expExpansion
end AdS5CFT4.Localization.CurvatureWeakJet
