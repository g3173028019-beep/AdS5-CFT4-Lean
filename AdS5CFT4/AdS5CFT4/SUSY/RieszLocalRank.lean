import AdS5CFT4.SUSY.RieszPathDerivative
/-! The rank of the actual cluster projector (not an assigned spectral
multiplicity) is locally constant along every continuous Hermitian path.
This makes exact degeneracies or crossings within the isolated contour
harmless, without any assumption about individual eigenbranch labels. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

lemma nat_dist_one(a b:ℕ)(h:dist (a:ℝ) (b:ℝ)<1):a=b:=by
  rw [Real.dist_eq,abs_sub_lt_iff] at h
  rcases h with ⟨A,B⟩
  have C:(a:ℝ)<(b+1:ℕ):=by push_cast;linarith
  have D:(b:ℝ)<(a+1:ℕ):=by push_cast;linarith
  have E:a<b+1:=by exact_mod_cast C
  have F:b<a+1:=by exact_mod_cast D
  omega

theorem actual_local_rank{X:Type*}[TopologicalSpace X](H:X→Mat J)
    (hH:∀t,(H t).IsHermitian)(t₀:X)(D:ContinuousAt H t₀)
    (c:ℂ)(r:ℝ)(hr:0<r)(G₀:contourFree (H t₀) c r):
    ∀ᶠ t in 𝓝 t₀,contourFree (H t) c r ∧
      (projector (H t) c r).rank=(projector (H t₀) c r).rank:=by
  have Q:ContinuousAt (fun t=>projector (H t) c r) t₀:=
    (actual_projector_continuousAt (H t₀) c r hr.le G₀).comp D
  let F:=fun t=>((projector (H t) c r).trace).re
  have C:ContinuousAt F t₀:=Complex.continuous_re.continuousAt.comp
    ((continuous_id.matrix_trace).continuousAt.comp Q)
  have E:∀ᶠ t in 𝓝 t₀,dist (F t) (F t₀)<1:=Metric.tendsto_nhds.mp C.tendsto 1 zero_lt_one
  have V:=D.tendsto.eventually ((free_open c r).mem_nhds G₀)
  filter_upwards [V,E] with t ht hE
  have E₁:=actual_rank_trace (hH t) c r hr ((physical_contour_free_iff (hH t) c r).mp ht)
  have E₀:=actual_rank_trace (hH t₀) c r hr ((physical_contour_free_iff (hH t₀) c r).mp G₀)
  have J₁: F t=((projector (H t) c r).rank:ℝ):=by
    unfold F
    rw [←E₁,Complex.natCast_re]
  have J₀: F t₀=((projector (H t₀) c r).rank:ℝ):=by
    unfold F
    rw [←E₀,Complex.natCast_re]
  rw [J₁,J₀] at hE
  exact ⟨ht,nat_dist_one _ _ hE⟩

#print axioms actual_local_rank
end AdS5CFT4.SUSY.Riesz
