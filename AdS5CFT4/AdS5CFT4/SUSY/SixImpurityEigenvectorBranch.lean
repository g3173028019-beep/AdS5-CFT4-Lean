import AdS5CFT4.SUSY.SixImpurityEigenvector
noncomputable section
namespace AdS5CFT4.SUSY.SixImpurity
open Filter Matrix
open scoped Topology
lemma continuous_param_comp {V:Type*}[TopologicalSpace V](g:ℝ→ℝ→V)
    (G:Continuous (fun p:ℝ×ℝ=>g p.1 p.2))(f:ℝ→ℝ)(x:ℝ)
    (C:Tendsto f (𝓝 0) (𝓝 x)):
    Tendsto (fun t=>g t (f t)) (𝓝 0) (𝓝 (g 0 x)):=by
  exact G.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds C)
lemma component_tendsto {V:Type*}[TopologicalSpace V]{I:Type*}
    (g:ℝ→I→V)(z:I→V)(i:I)(H:Tendsto g (𝓝 0) (𝓝 z)):
    Tendsto (fun t=>g t i) (𝓝 0) (𝓝 (z i)):=
  (continuous_apply i).continuousAt.tendsto.comp H
theorem selected_vec_branch {n x:ℝ}(h:4≤n)(E:p0 n x=0)(f:ℝ→ℝ)
    (f0:f 0=x)(C:Tendsto f (𝓝 0) (𝓝 x))(R:∀ᶠ t in 𝓝 0,char n t (f t)=0):
    let v:=fun t=>eigvec n t (f t)
    v 0≠0 ∧ Tendsto v (𝓝 0) (𝓝 (v 0)) ∧
      ∀ᶠ t in 𝓝 0,v t≠0 ∧ pencil n t *ᵥ v t=f t • v t:=by
  dsimp
  have P:0<x:=(simple_positive_root h E).1
  have N:0<n:=by linarith
  have V0:eigvec n 0 (f 0) 0≠0:=by rw [f0,vec_first_zero N.ne'];positivity
  have T:Tendsto (fun t=>eigvec n t (f t)) (𝓝 0) (𝓝 (eigvec n 0 (f 0))):=by
    rw [f0]
    exact continuous_param_comp (eigvec n) (eigvec_continuous n) f x C
  have B:Tendsto (fun t=>eigvec n t (f t) 0) (𝓝 0) (𝓝 (eigvec n 0 (f 0) 0)):=
    component_tendsto _ _ 0 T
  refine ⟨fun H=>V0 (congrFun H 0),T,?_⟩
  filter_upwards [R,B.eventually_ne V0] with t ht ht'
  exact ⟨fun Z=>ht' (congrFun Z 0),cross_eigen n t (f t) ht⟩

#print axioms selected_vec_branch
end AdS5CFT4.SUSY.SixImpurity
