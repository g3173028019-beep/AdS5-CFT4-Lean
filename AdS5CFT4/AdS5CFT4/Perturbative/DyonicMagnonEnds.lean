import AdS5CFT4.Perturbative.DyonicMagnonCharges

/-! # The internal spinning mode decays despite its unbounded phase

The charged solution has the same asymptotic equatorial momentum p as the
neutral magnon. Its second Cartesian complex plane may rotate forever;
only its radius decays. No limit of this oscillating phase is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Dyonic
open Real Filter
open scoped Topology

theorem second_radius (k : Motion) (t σ : ℝ) :
    point k t σ 2^2+point k t σ 3^2=k.s^2*h (U k t σ)^2:=by
  rw [point_frame];simp [rot4]
  linear_combination k.s^2*h (U k t σ)^2*Real.sin_sq_add_cos_sq (V k t σ)
theorem vacuum_ends (k : Motion) (t : ℝ) :
    let radius:=fun σ=>point k t σ 2^2+point k t σ 3^2;
    Tendsto radius atTop (𝓝 0) ∧ Tendsto radius atBot (𝓝 0) ∧
    Tendsto (fun σ=>point k t σ 0) atTop (𝓝 (cos t*k.c-sin t*k.s)) ∧
    Tendsto (fun σ=>point k t σ 1) atTop (𝓝 (sin t*k.c+cos t*k.s)) ∧
    Tendsto (fun σ=>point k t σ 0) atBot (𝓝 (cos t*k.c+sin t*k.s)) ∧
    Tendsto (fun σ=>point k t σ 1) atBot (𝓝 (sin t*k.c-cos t*k.s)):=by
  dsimp only;simp_rw [second_radius]
  obtain ⟨X,Y⟩:=uends k t;obtain ⟨a,b,c,d⟩:=far
  have N:=((a.comp X).const_mul k.s)
  have M:=((b.comp Y).const_mul k.s)
  have T (σ : ℝ) :=point_frame k t σ
  simp_rw [T]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [Function.comp_def] using ((c.comp X).pow 2).const_mul (k.s^2)
  · simpa [Function.comp_def] using ((d.comp Y).pow 2).const_mul (k.s^2)
  · simpa [rot4,Function.comp_def] using (N.const_mul (sin t)).const_sub (cos t*k.c)
  · simpa [rot4,Function.comp_def] using (N.const_mul (cos t)).const_add (sin t*k.c)
  · simpa [rot4,Function.comp_def] using (M.const_mul (sin t)).const_sub (cos t*k.c)
  · simpa [rot4,Function.comp_def,sub_eq_add_neg] using (M.const_mul (cos t)).const_add (sin t*k.c)

theorem actual_momentum (p ξ t : ℝ) (P : 0<p) (Q : p<2*π) :
    let k:=actual P Q ξ
    Tendsto (fun σ=>point k t σ 0) atTop (𝓝 (cos (t+p/2))) ∧
    Tendsto (fun σ=>point k t σ 1) atTop (𝓝 (sin (t+p/2))) ∧
    Tendsto (fun σ=>point k t σ 0) atBot (𝓝 (cos (t-p/2))) ∧
    Tendsto (fun σ=>point k t σ 1) atBot (𝓝 (sin (t-p/2))) :=by
  have H:=(vacuum_ends (actual P Q ξ) t).2.2
  simpa only [actual,cos_add,cos_sub,sin_add,sin_sub] using H
end AdS5CFT4.Perturbative.GiantMagnon.Dyonic
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Dyonic.actual_momentum
