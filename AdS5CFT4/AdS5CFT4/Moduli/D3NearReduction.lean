import AdS5CFT4.Moduli.D3NearSlope
import AdS5CFT4.Moduli.D3NearComparison
import AdS5CFT4.Moduli.D3JostGamma

/-! A low-energy transmission theorem for actual full exterior
solutions. Fixed-radius convergence is propagated through the nonuniform
D3 crossover; the conclusion does not assume overlap values or derivatives. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Near
open Complex Real Set Filter
open scoped Topology
theorem crosses (D:∀a:ℝ,Data a)(E:Data 0){C:ℂ}
    (data0:Tendsto (fun a:ℝ↦(D a).g 1) (𝓝[>] 0) (𝓝 (E.g 1)))
    (data1:Tendsto (fun a:ℝ↦(D a).v 1) (𝓝[>] 0) (𝓝 (E.v 1)))
    (edge:Tendsto E.g (𝓝[>] 0) (𝓝 C)):
    Tendsto (fun a:ℝ↦(D a).g a) (𝓝[>] 0) (𝓝 C) ∧
    Tendsto (fun a:ℝ↦(a:ℂ)*(D a).v a) (𝓝[>] 0) (𝓝 0) :=by
  have small:Tendsto (fun a:ℝ↦a) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have difference :Tendsto (fun a:ℝ↦shift (D a) E) (𝓝[>] 0) (𝓝 0):=by
    unfold shift;simpa using (data0.sub_const (E.g 1)).norm.add ((data1.sub_const (E.v 1)).norm.div_const 4)
  have size:Tendsto (fun a:ℝ↦stateSize (D a)) (𝓝[>] 0) (𝓝 (stateSize E)) :=
    (data0.norm.const_mul 2).add (data1.norm.div_const 2)
  have pos:∀ᶠ a:ℝ in 𝓝[>] 0,0<a ∧ a≤1 := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with a h k
    exact ⟨h,le_of_lt k⟩
  constructor
  · have err:Tendsto (fun a:ℝ↦(D a).g a-E.g a) (𝓝[>] 0) (𝓝 0):=by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero' (.of_forall (fun _↦norm_nonneg _)) _ (by simpa using (difference.const_mul 2).add (small.mul size))
      filter_upwards [pos] with a ha using uniform_comparison (D a) E ha.1 ha.2 a ⟨le_refl _,ha.2⟩
    simpa using err.add edge
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (.of_forall (fun _↦norm_nonneg _)) _
      (by simpa using ((small.pow 4).mul data1.norm).add ((small.const_mul 2).mul size))
    filter_upwards [pos] with a h using crossover_slope (D a) h.1 h.2

theorem d3_probability (D:∀a:ℝ,Data a)(E:Data 0)(f fp:ℝ→ℂ)
    (g:∀a:ℝ,0<a→(a:ℂ)^4*f a=(D a).g a)
    (s:∀a:ℝ,0<a→4*(a:ℂ)^4*f a+(a:ℂ)^5*fp a=(a:ℂ)*(D a).v a)
    (data0:Tendsto (fun a:ℝ↦(D a).g 1) (𝓝[>] 0) (𝓝 (E.g 1)))
    (data1:Tendsto (fun a:ℝ↦(D a).v 1) (𝓝[>] 0) (𝓝 (E.v 1)))
    (edge:Tendsto E.g (𝓝[>] 0) (𝓝 Jost.freeDatum)):
    Tendsto (fun a:ℝ↦absorption a (f a) (fp a)/a^8) (𝓝[>] 0) (𝓝 (π^2/256)) :=by
  obtain ⟨ge,ve⟩:=crosses D E data0 data1 edge
  have norm:=Jost.datum_norm
  have nz:Jost.freeDatum≠0:=by intro h;simp [h] at norm; linarith [show 0 < 8/π by positivity]
  have comp:=probability_limit (f:=f) (fp:=fp) nz
    (ge.congr' (by filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a ha using (g a ha).symm))
    (ve.congr' (by filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a ha using (s a ha).symm))
  have e:1/(4*‖Jost.freeDatum‖^4)=π^2/256:=by
    rw [show ‖Jost.freeDatum‖^4=(‖Jost.freeDatum‖^2)^2 by ring,norm];field_simp <;> ring
  rw [e] at comp;exact comp

#print axioms d3_probability
end AdS5CFT4.Moduli.Absorb.Near
