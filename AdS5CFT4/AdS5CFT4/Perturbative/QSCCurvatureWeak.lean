import AdS5CFT4.Perturbative.QSCCurvaturePhysical

/-! Genuine weak endpoint of the finite-g selected QSC curvature.
Dominated convergence on the measured two-angle torus, after the
constant digamma term has been rigorously canceled and the Bose
kernel has a uniform fourth-order remainder. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Curvature
open Real Complex Set MeasureTheory Filter BES
open scoped Topology

theorem chord_bound(p:ℝ×ℝ):|chord p|≤4:=by
  unfold chord
  rw [abs_mul,show |(2:ℝ)|=2 by norm_num]
  linarith [abs_sub_le (Real.cos p.1) 0 (Real.cos p.2),abs_cos_le_one p.1,abs_cos_le_one p.2,
    show |Real.cos p.1-0|=|Real.cos p.1| by simp,
    show |0-Real.cos p.2|=|Real.cos p.2| by simp]

def scaledGamma(g:ℝ)(p:ℝ×ℝ):ℝ:=regGamma (g*chord p)/g^2

theorem regGamma_nonneg(a:ℝ):0≤regGamma a:=by
  unfold regGamma
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  exact (density_bounds a T).1

theorem scaled_remainder(g:ℝ)(G:g≠0)(p:ℝ×ℝ):
    0≤chord p^2*zeta 3-scaledGamma g p ∧
    chord p^2*zeta 3-scaledGamma g p≤g^2*chord p^4*zeta 5:=by
  have H:=gamma_uniform_remainder (g*chord p)
  have P:0<g^2:=sq_pos_of_ne_zero G
  have E:chord p^2*zeta 3-scaledGamma g p=
      ((g*chord p)^2*zeta 3-regGamma (g*chord p))/g^2:=by
    unfold scaledGamma
    field_simp [G]
    <;> ring
  rw [E]
  exact ⟨div_nonneg H.1 P.le,(div_le_iff₀ P).mpr (by nlinarith [H.2])⟩

theorem gamma_scaled_bound(g:ℝ)(G:g≠0)(p:ℝ×ℝ):|scaledGamma g p|≤16*zeta 3:=by
  have N:0≤scaledGamma g p:=div_nonneg (regGamma_nonneg _) (sq_nonneg _)
  rw [abs_of_nonneg N]
  have A:= (scaled_remainder g G p).1
  have B:chord p^2≤16:=by
    have H:=chord_bound p
    rw [←sq_abs]
    nlinarith [abs_nonneg (chord p)]
  have Z:=zetaPos (s:=3) (by decide)
  exact (sub_nonneg.mp A).trans (mul_le_mul_of_nonneg_right B Z.le)

theorem scaled_limit (p:ℝ×ℝ):Tendsto (fun g=>scaledGamma g p) (𝓝[>] (0:ℝ)) (𝓝 (chord p^2*zeta 3)):=by
  have J:∀ᶠ g:ℝ in 𝓝[>] (0:ℝ),g∈Ioi (0:ℝ):=self_mem_nhdsWithin
  have E:∀ᶠ g:ℝ in 𝓝[>] 0,g≠0:=J.mono (fun x H=>(show 0<x from H).ne')
  have B:Tendsto (fun g:ℝ=>g^2*chord p^4*zeta 5) (𝓝[>] 0) (𝓝 0):=by
    have C:Continuous (fun g:ℝ=>g^2*chord p^4*zeta 5):=by fun_prop
    simpa using C.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  have Z:Tendsto (fun g=>chord p^2*zeta 3-scaledGamma g p) (𝓝[>] 0) (𝓝 0):=
    squeeze_zero' (E.mono (fun g G=>(scaled_remainder g G p).1))
      (E.mono (fun g G=>(scaled_remainder g G p).2)) B
  have D:Tendsto (fun _g:ℝ=>chord p^2*zeta 3) (𝓝[>] 0) (𝓝 (chord p^2*zeta 3)):=tendsto_const_nhds
  convert D.sub Z using 1
  · funext g
    ring
  · ring


#print axioms scaled_remainder
#print axioms scaled_limit
end AdS5CFT4.Perturbative.QSC.Curvature
