import AdS5CFT4.Localization.IndexHaarInfiniteTailCoeff
/-! True rank-uniform removal of the winding cutoff.  The source
amplification stays strictly inside any slightly larger compact
confined chamber; its finite-index integral is bounded independently
of color. The earlier deterministic rank-dependent domination is used
only to pass to the actual full integrand at a fixed rank. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset MeasureTheory Filter SchurGas Real
open scoped Topology
noncomputable section

theorem finite_cut_diff(N:ℕ)(c:ℕ→ℝ)(H:Summable (fun i=>|c i|)){K L:ℕ}(E:K≤L)
    {δ:ℝ}(D:0<δ):
    |finiteIndex N (fun i:Fin L=>c i)-finiteIndex N (fun i:Fin K=>c i)|≤
      δ*finiteIndex N (fun i:Fin L=>boosted c K δ i):=by
  have I:=finite_cut_i N c H L
  have J:=finite_cut_i N c H K
  have B:=finite_cut_i N (boosted c K δ) (boosted_summable c H K D) L
  rw [finite_cut_read N c L,finite_cut_read N c K,←integral_sub I J,finite_cut_read N (boosted c K δ) L,←integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (I.sub J).abs (B.const_mul δ)
  intro x
  change |realDensity x*exp (cutSource c L x)-realDensity x*exp (cutSource c K x)|≤
    δ*(realDensity x*exp (cutSource (boosted c K δ) L x))
  rw [←mul_sub,abs_mul,abs_of_nonneg (density_nonneg x)]
  exact (mul_le_mul_of_nonneg_left (boosted_exp_difference c E D x) (density_nonneg x)).trans_eq (by ring)

def capConstant(c:ℕ→ℝ)(q':ℝ):ℝ:=exp ((total c+1)/(1-q'))

theorem finite_uniform_tail(N:ℕ)(c:ℕ→ℝ)(H:Summable (fun i=>|c i|)){K L:ℕ}(E:K≤L)
    {q q' δ:ℝ}(Q:∀i,|c i|≤q)(QQ:q≤q')(Q1:q'<1)
    (D:0<δ)(D1:δ≤1)(D2:2*δ≤q')(R:remaining c K≤δ^2):
    |finiteIndex N (fun i:Fin L=>c i)-finiteIndex N (fun i:Fin K=>c i)|≤δ*capConstant c q':=by
  apply (finite_cut_diff N c H E D).trans
  apply mul_le_mul_of_nonneg_left _ D.le
  apply finite_domination N (fun i:Fin L=>boosted c K δ i) q' (total c+1) Q1
  · intro i;exact boosted_bound c H K Q QQ D D1 D2 R i
  · rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>|boosted c K δ i|) L]
    exact (boosted_sum c H E D R).trans (by linarith)

theorem full_uniform_tail(N:ℕ)(c:ℕ→ℝ)(H:Summable (fun i=>|c i|))(K:ℕ)
    {q q' δ:ℝ}(Q:∀i,|c i|≤q)(QQ:q≤q')(Q1:q'<1)
    (D:0<δ)(D1:δ≤1)(D2:2*δ≤q')(R:remaining c K≤δ^2):
    |fullIndex N c-finiteIndex N (fun i:Fin K=>c i)|≤δ*capConstant c q':=by
  have T:=((cut_to_full N c H).sub (tendsto_const_nhds (x:=finiteIndex N (fun i:Fin K=>c i)))).abs
  apply le_of_tendsto T
  filter_upwards [eventually_ge_atTop K] with L E
  exact finite_uniform_tail N c H E Q QQ Q1 D D1 D2 R

theorem uniform_removal (c:ℕ→ℝ)(H:Summable (fun i=>|c i|)){q:ℝ}(Q:∀i,|c i|≤q)(Q1:q<1)
    {ε:ℝ}(E:0<ε):
    ∀ᶠK:ℕ in atTop,∀N:ℕ,|fullIndex N c-finiteIndex N (fun i:Fin K=>c i)|<ε:=by
  let q':=(q+1)/2
  have Q0:0≤q:=(abs_nonneg (c 0)).trans (Q 0)
  have QP:0<q':=by dsimp [q'];linarith
  have QQ:q≤q':=by dsimp [q'];linarith
  have Q'1:q'<1:=by dsimp [q'];linarith
  let C:=capConstant c q'
  have CP:0<C:=exp_pos _
  let δ:=min 1 (min (q'/4) (ε/(2*C)))
  have D:0<δ:=lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have D1:δ≤1:=min_le_left _ _
  have D2:2*δ≤q':=by
    have A:δ≤q'/4:=(min_le_right _ _).trans (min_le_left _ _)
    linarith
  have DE:δ*C<ε:=by
    have A:δ≤ε/(2*C):=(min_le_right _ _).trans (min_le_right _ _)
    have J:δ*(2*C)≤ε:=(le_div_iff₀ (by positivity : 0<2*C)).1 A
    nlinarith
  filter_upwards [(remaining_zero c H).eventually (gt_mem_nhds (pow_pos D 2))] with K R
  intro N
  exact (full_uniform_tail N c H K Q QQ Q'1 D D1 D2 R.le).trans_lt DE

#print axioms full_uniform_tail
#print axioms uniform_removal
end
end AdS5CFT4.Localization.IndexHaarStable
