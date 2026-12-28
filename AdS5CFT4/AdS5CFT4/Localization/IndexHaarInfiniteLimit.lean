import AdS5CFT4.Localization.IndexHaarInfiniteUniform

/-! True infinite-winding confined ordinary U(N) Weyl integral for
absolutely summable real coefficients of modulus strictly below one.
The all-rank cutoff estimate and actual finite-cutoff rank limit
jointly prove the entire Euler-product limit. This is not a complex
fugacity analytic continuation or a nonconfining saddle statement. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset MeasureTheory Filter Real
open scoped Topology
noncomputable section

def eulerProduct(c:ℕ→ℝ):ℝ:=exp (∑'i,-log (1-c i))

theorem log_summable(c:ℕ→ℝ)(H:Summable (fun i=>|c i|)){q:ℝ}
    (Q:∀i,|c i|≤q)(Q1:q<1):
    Summable (fun i=> -log (1-c i)):=
  (H.mul_right (1-q)⁻¹).of_norm_bounded (fun i=>by
    simpa only [Real.norm_eq_abs,div_eq_mul_inv] using log_abs_bound Q1 (Q i))

theorem euler_limit(c:ℕ→ℝ)(H:Summable (fun i=>|c i|)){q:ℝ}(Q:∀i,|c i|≤q)(Q1:q<1):
    Tendsto (fun K:ℕ=>∏i:Fin K,(1-c i)⁻¹) atTop (𝓝 (eulerProduct c)):=by
  have T: Tendsto (fun K:ℕ=>exp (∑i∈range K,-log (1-c i))) atTop (𝓝 (eulerProduct c)):=
    continuous_exp.continuousAt.tendsto.comp (log_summable c H Q Q1).hasSum.tendsto_sum_nat
  apply T.congr
  intro K
  rw [finite_product_log (fun i:Fin K=>c i) (fun i=>(Q i).trans_lt Q1)]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i:ℕ=> -log (1-c i)) K).symm

theorem actual_infinite_index_limit(c:ℕ→ℝ)(H:Summable (fun i=>|c i|)){q:ℝ}
    (Q:∀i,|c i|≤q)(Q1:q<1):
    Tendsto (fun N:ℕ=>fullIndex N c) atTop (𝓝 (eulerProduct c)):=by
  apply Metric.tendsto_nhds.mpr
  intro ε E
  have A:=uniform_removal c H Q Q1 (show 0<ε/3 by positivity)
  have B:=Metric.tendsto_nhds.mp (euler_limit c H Q Q1) (ε/3) (by positivity)
  obtain ⟨K,AK,BK⟩:=(A.and B).exists
  have C:=Metric.tendsto_nhds.mp (finite_index_limit (fun i:Fin K=>c i) (fun i=>(Q i).trans_lt Q1)) (ε/3) (by positivity)
  filter_upwards [C] with N CN
  rw [Real.dist_eq] at BK CN ⊢
  have HA:=AK N
  calc
    _=|(fullIndex N c-finiteIndex N (fun i:Fin K=>c i))+
      (finiteIndex N (fun i:Fin K=>c i)-(∏i:Fin K,(1-c i)⁻¹))+
      ((∏i:Fin K,(1-c i)⁻¹)-eulerProduct c)|:=by congr 1;ring
    _≤|fullIndex N c-finiteIndex N (fun i:Fin K=>c i)|+
      |finiteIndex N (fun i:Fin K=>c i)-(∏i:Fin K,(1-c i)⁻¹)|+
      |(∏i:Fin K,(1-c i)⁻¹)-eulerProduct c|:=(abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _<ε:=by linarith

theorem strict_chamber_uniform(c:ℕ→ℝ)(H:Summable (fun i=>|c i|))(Q:∀i,|c i|<1):
    ∃q:ℝ,q<1 ∧ ∀i,|c i|≤q:=by
  have A:∀ᶠi:ℕ in atTop,|c i|<(1:ℝ)/2:=H.tendsto_atTop_zero.eventually
    (gt_mem_nhds (by norm_num: (0:ℝ)<1/2))
  obtain ⟨K,HK⟩:=eventually_atTop.1 A
  have head(L:ℕ):∃q:ℝ,q<1 ∧ 1/2≤q ∧ ∀i<L,|c i|≤q:=by
    induction L with
    | zero=>exact ⟨1/2,by norm_num,le_rfl,fun i I=>False.elim (by omega)⟩
    | succ L IH=>
      obtain ⟨q,Qq,Hq,bq⟩:=IH
      refine ⟨max q |c L|,max_lt Qq (Q L),Hq.trans (le_max_left _ _),?_⟩
      intro i I
      by_cases J:i<L
      · exact (bq i J).trans (le_max_left _ _)
      · have E:i=L:=by omega
        subst i;exact le_max_right _ _
  obtain ⟨q,hq,hq0,B⟩:=head K
  refine ⟨q,hq,?_⟩
  intro i
  by_cases I:i<K
  · exact B i I
  · exact (HK i (le_of_not_gt I)).le.trans hq0

theorem actual_confined_real_index(c:ℕ→ℝ)(H:Summable (fun i=>|c i|))(Q:∀i,|c i|<1):
    Tendsto (fun N:ℕ=>fullIndex N c) atTop (𝓝 (eulerProduct c)):=by
  obtain ⟨q,Q1,Qq⟩:=strict_chamber_uniform c H Q
  exact actual_infinite_index_limit c H Qq Q1

#print axioms actual_infinite_index_limit
#print axioms actual_confined_real_index
end
end AdS5CFT4.Localization.IndexHaarStable
