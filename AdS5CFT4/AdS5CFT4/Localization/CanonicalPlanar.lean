import AdS5CFT4.Localization.CanonicalTightness

/-! # The fixed-filling limit of the actual annealed exterior Wilson loop
One takes k_N/N -> ν strictly between zero and one. Compact-uniform
fugacity convergence and the two character tails justify passage through
the finite-rank variational problem, without hypothesizing a saddle,
large deviations or independence of bare eigenvalues. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CanonicalObservable

theorem mode_cost_limit : Tendsto (fun N : ℕ ↦ log (N+1:ℝ)/N) atTop (𝓝 0) := by
  have realL := tendsto_pow_log_div_mul_add_atTop (1:ℝ) (-1) 1 one_ne_zero
  have plus : Tendsto (fun N : ℕ ↦ (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact (realL.comp plus).congr (fun N ↦ by simp [Function.comp_def])

theorem continuum_bdd {u ν : ℝ} (hu : 0≤u) (k : ℕ → ℕ) (hk : ∀ N,k N≤N)
    (frac : Tendsto (fun N ↦ filling N (k N)) atTop (𝓝 ν)) :
    BddBelow (Set.range (continuum u ν)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨z,rfl⟩
  apply ge_of_tendsto (limiting hu k frac z)
  filter_upwards [eventually_ge_atTop 1] with N hn using nonnegative hn (hk N) u z

theorem fixed_filling_limit {u ν : ℝ} (hu : 0≤u) (hν : 0<ν) (hν' : ν<1)
    (k : ℕ → ℕ) (hk : ∀ N,k N≤N) (frac : Tendsto (fun N ↦ filling N (k N)) atTop (𝓝 ν)) :
    Tendsto (fun N ↦ rate N (k N) u) atTop (𝓝 (level u ν)) := by
  have bdd := continuum_bdd hu k hk frac
  let a := min ν (1-ν)/2
  have ha : 0<a := by unfold a; exact div_pos (lt_min hν (by linarith)) (by norm_num)
  have a1 : a<ν := by unfold a;linarith [min_le_left ν (1-ν)]
  have a2 : ν<1-a := by unfold a;linarith [min_le_right ν (1-ν)]
  let M := |continuum u ν 0|+3
  have Mp : 0<M := by unfold M;positivity
  have M0 : continuum u ν 0<M-1 := by unfold M;linarith [le_abs_self (continuum u ν 0)]
  let R := M/a
  have fa := frac.eventually (lt_mem_nhds a1)
  have fb := frac.eventually (gt_mem_nhds a2)
  have V0 := (limiting hu k frac 0).eventually (gt_mem_nhds M0)
  have cost1 := mode_cost_limit.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  rw [Metric.tendsto_nhds];intro ε hε
  have d : 0<ε/3 := by positivity
  obtain ⟨_,⟨z,rz⟩,hz⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (continuum u ν))
    (by change level u ν<level u ν+ε/3;linarith)
  subst rz
  have Vz := (limiting hu k frac z).eventually (gt_mem_nhds (show continuum u ν z<continuum u ν z+ε/3 by linarith))
  have unif := (Metric.tendstoUniformlyOn_iff.mp (compact_limit hu k hk frac R)) (ε/3) d
  have cost := mode_cost_limit.eventually (gt_mem_nhds d)
  filter_upwards [eventually_ge_atTop 1,fa,fb,V0,cost1,Vz,unif,cost] with N n hfa hfb vm cm vz uu cc
  change a<filling N (k N) at hfa
  change filling N (k N)<1-a at hfb
  change potential N (k N) u 0<M-1 at vm
  change log (N+1:ℝ)/N<1 at cm
  change log (N+1:ℝ)/N<ε/3 at cc
  change potential N (k N) u z<continuum u ν z+ε/3 at vz
  have kp : 0<k N := by
    by_contra! no
    have e : k N=0 := by omega
    simp [filling,e] at hfa
    linarith
  obtain ⟨q,hq⟩ := mode_upper kp (hk N) u
  have low := coefficient_le (hk N) u 0
  have hM : potential N (k N) u q≤M := by linarith
  have co := coercive (k:=k N) n u q
  have qR : q∈Set.Icc (-R) R := by
    constructor
    · by_cases sign : 0≤q
      · exact (neg_nonpos.mpr (div_nonneg Mp.le ha.le)).trans sign
      · have l := mul_le_mul_of_nonneg_right hfa.le (neg_nonneg.mpr (le_of_not_ge sign))
        have d' : -q≤M/a := (le_div_iff₀ ha).mpr (by nlinarith only [l,co.1,hM])
        linarith
    · by_cases sign : 0≤q
      · have l := mul_le_mul_of_nonneg_right (show a≤1-filling N (k N) by linarith) sign
        exact (le_div_iff₀ ha).mpr (by nlinarith only [l,co.2,hM])
      · exact (le_of_not_ge sign).trans (div_nonneg Mp.le ha.le)
  have U := uu q qR
  rw [Real.dist_eq,abs_lt] at U
  have I : level u ν≤continuum u ν q := csInf_le bdd ⟨q,rfl⟩
  have upper := coefficient_le (hk N) u z
  rw [Real.dist_eq,abs_lt];constructor <;> linarith

#print axioms fixed_filling_limit
end AdS5CFT4.Localization.CanonicalObservable
