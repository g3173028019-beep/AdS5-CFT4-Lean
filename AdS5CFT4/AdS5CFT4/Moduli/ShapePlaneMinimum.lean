import AdS5CFT4.Moduli.ShapePlaneInfimum
/-! Limit of the *value*, irrespective of existence, uniqueness, or
smooth parameter-dependence of a nonlinear minimizing graph. -/
noncomputable section
namespace AdS5CFT4.Moduli.Shape
open Real Filter Set MeasureTheory
open scoped Topology
theorem minimum_variation {l u:V}(box:l≤u)(W H:V→ℝ)(c:ContinuousOn W (Icc l u))
    (pos:∀q∈Icc l u,0≤W q)(R:regular (Icc l u) H)
    (j:∀q∈Icc l u,∀i,DifferentiableAt ℝ (fun x=>W x*grad H x i) q)
    (pde:∀q∈Icc l u,(∑i:Fin 3,grad (fun x=>W x*grad H x i) q i)=0):
    Tendsto (fun t:ℝ=>(leastArea l u W H t-leastArea l u W H 0)/t^2) (𝓝[≠] 0)
      (𝓝 (energy l u W H H/2)):=by
  have A:=least_bounds box W H c pos R j pde
  have z:=A 0 (by simp)
  simp at z
  rw [le_antisymm z.2 z.1]
  obtain ⟨M,b⟩:=isCompact_Icc.bddAbove_image (dot_cont R.2 R.2)
  have small:∀ᶠ t:ℝ in 𝓝[≠] 0, t^2*M<1:=by
    have C:ContinuousAt (fun t:ℝ=>t^2*M) 0:=by fun_prop
    exact (C.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by norm_num)
  let Q:=energy l u W H H
  let K:=quartic l u W H
  have lim:Tendsto (fun t:ℝ=>Q/2-t^2*K/2) (𝓝[≠] 0) (𝓝 (Q/2)):=by
    have C:ContinuousAt (fun t:ℝ=>Q/2-t^2*K/2) 0:=by fun_prop
    simpa using C.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin,small] with t (nt:t≠0) ht
    have Ht:=A t (fun q hq=>(mul_le_mul_of_nonneg_left (b ⟨q,hq,rfl⟩) (sq_nonneg t)).trans ht.le)
    apply (le_div_iff₀ (sq_pos_of_ne_zero nt)).mpr
    dsimp [Q,K];linarith only [Ht.1]
  · filter_upwards [self_mem_nhdsWithin,small] with t (nt:t≠0) ht
    have Ht:=A t (fun q hq=>(mul_le_mul_of_nonneg_left (b ⟨q,hq,rfl⟩) (sq_nonneg t)).trans ht.le)
    apply (div_le_iff₀ (sq_pos_of_ne_zero nt)).mpr
    dsimp [Q];linarith only [Ht.2]
#print axioms minimum_variation
end AdS5CFT4.Moduli.Shape
