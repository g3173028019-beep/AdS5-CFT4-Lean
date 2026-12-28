import AdS5CFT4.Gauge.ChaosNearbyPoleZero
/-! # Actual simple nearby pole, its nonzero residue on a transverse slice
The analytic resolved determinant has a strictly nonzero r derivative at
the tip. Continuity of the actual partial derivative keeps this true along
the nearby zero-denominator curve. No meromorphic numerator is guessed.
-/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Complex Set Filter Rad
open AdS5CFT4.Gauge.VectorShear (zero)
open scoped Topology ContDiff
def rder (D:ShootParam→ℂ) (p:ShootParam):ℂ:=fderiv ℂ D p (0,1)
theorem slice_derivative {D:ShootParam→ℂ} {p:ShootParam} (h:DifferentiableAt ℂ D p):
    HasDerivAt (fun r=>D (p.1,r)) (rder D p) p.2:=by
  let L:ℂ→L[ℂ] ShootParam:=ContinuousLinearMap.inr ℂ ℂ ℂ
  have a:HasFDerivAt (fun r:ℂ=>(p.1,r)) L p.2:=
    (L.hasFDerivAt.add_const (p.1,0)).congr_of_eventuallyEq (by filter_upwards with r;ext <;>simp [L])
  have b:=h.hasFDerivAt.comp p.2 a
  have c:=b.hasDerivAt
  exact c
theorem simple_partial_cont {D:ShootParam→ℂ} {b K:ℂ}
    (C:ContDiffAt ℂ ω D (0,b)) (nz:K≠0)
    (E:∀ᶠ t:ℂ in 𝓝 b,D (0,t)=K*(t-b)):
    ∀ᶠ p:ShootParam in 𝓝 (0,b),DifferentiableAt ℂ D p ∧ rder D p≠0:=by
  have H0:HasDerivAt (fun t:ℂ=>K*(t-b)) K b:=by simpa using ((hasDerivAt_id b).sub_const b).const_mul K
  have H:HasDerivAt (fun t:ℂ=>D (0,t)) K b:=H0.congr_of_eventuallyEq E
  have k:=H.unique (slice_derivative (p:=(0,b)) (C.differentiableAt (by simp)))
  have cd:ContinuousAt (rder D) (0,b):=
    (C.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply continuousAt_const
  have c:=cd.eventually_ne (k ▸ nz)
  filter_upwards [C.analyticAt.eventually_analyticAt,c] with p h ne
  exact ⟨h.differentiableAt,ne⟩
theorem residue_limit {D N:ℂ→ℂ} {b K:ℂ} (d:HasDerivAt D K b) (z:D b=0)
    (nz:K≠0) (c:ContinuousAt N b) (n:N b≠0):
    Tendsto (fun t=>(t-b)*(-N t/D t)) (𝓝[≠] b) (𝓝 (-N b/K)) ∧ -N b/K≠0:=by
  have s:Tendsto (fun t=>(D t)/(t-b)) (𝓝[≠] b) (𝓝 K):=by
    apply d.tendsto_slope.congr'
    filter_upwards with t;rw [slope_def_field,z,sub_zero]
  have v:=(c.tendsto.mono_left nhdsWithin_le_nhds).neg.div s nz
  refine ⟨v.congr' ?_,div_ne_zero (neg_ne_zero.mpr n) nz⟩
  filter_upwards [self_mem_nhdsWithin] with t h
  have ne:t-b≠0:=sub_ne_zero.mpr (show t≠b from h)
  change -N t/(D t/(t-b))=(t-b)*(-N t/D t)
  by_cases e:D t=0
  · simp [e]
  · field_simp [ne,e] <;>ring
theorem actual_residue:
    ∃h n s:ℝ,∃r:ℂ→ℂ,r 0=Star.poleSlope ∧ DifferentiableAt ℂ r 0 ∧
      ∀ᶠ e:ℂ in 𝓝 0,good h n s (e,r e) ∧ DEN h n (e,r e)=0 ∧
        NUM h s (e,r e)≠0 ∧ rder (DEN h n) (e,r e)≠0 ∧
        Tendsto (fun t=>(t-r e)*retarded h n s (e,t)) (𝓝[≠] (r e))
          (𝓝 (-NUM h s (e,r e)/rder (DEN h n) (e,r e))) :=by
  obtain ⟨h,n,s,C,D,G⟩:=local_shoots Star.poleSlope
  have nz:2/(3*Star.profile zero)≠0:=div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) Star.nonzero_normal)
  have E:=pole_affine G
  obtain ⟨r,r0,rd,R,J⟩:=resolved_IFT nz C E
  have T:=graph_tendsto r0 rd
  have N0:NUM h s (0,Star.poleSlope)≠0:=by
    rw [(zero_affine G).self_of_nhds]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) Star.hv_nz) (by norm_num)) (sub_ne_zero.mpr Star.distinct_directions)
  have not0:=T.eventually (D.continuousAt.eventually_ne N0)
  refine ⟨h,n,s,r,r0,rd,?_⟩
  filter_upwards [T.eventually G,R,not0,T.eventually (simple_partial_cont C nz E),T.eventually D.analyticAt.eventually_continuousAt] with e g z NN p q
  have numC:ContinuousAt (fun t:ℂ=>NUM h s (e,t)) (r e):=
    q.comp (continuous_const.prodMk continuous_id).continuousAt
  exact ⟨g,z,NN,p.2,(residue_limit (slice_derivative p.1) z p.2 numC NN).1⟩
#print axioms actual_residue
end AdS5CFT4.Gauge.Chaos.Detune.Code

