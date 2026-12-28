import AdS5CFT4.Perturbative.GKPScalarFixedMomentumRoot

/-! The same nonprotected physical momentum state in the genuine
weak-but-finite invertible chart. Differentiate absolute E at fixed
physical k, not at fixed auxiliary Bethe rapidity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def fixedPhysicalEnergy(k g:ℝ):ℝ:=scalarHoleEnergy g (fixedPhysicalRapidity k g)

theorem actual_fixed_momentum_energy_jet{k g:ℝ}(C:∀ᶠ a in 𝓝 g,momentumChart a)(G:momentumChart g):
    HasDerivAt (fixedPhysicalEnergy k)
      (deriv (fun a=>scalarHoleEnergy a (fixedPhysicalRapidity k g)) g-
        eChord g (fixedPhysicalRapidity k g) (fixedPhysicalRapidity k g)*
          deriv (fun a=>holeMomentum a (fixedPhysicalRapidity k g)) g/
          pChord g (fixedPhysicalRapidity k g) (fixedPhysicalRapidity k g)) g:=by
  let u:=fixedPhysicalRapidity k g
  have A:Tendsto (fun h:ℝ=>g+h) (𝓝[≠] 0) (𝓝 g):=by
    have T:Tendsto (fun h:ℝ=>h) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using T.const_add g
  have B:=(fixedRapidity_cont_at (k:=k) C G).comp A
  have J:=actual_eChord_limit A B
  have T:=(actual_hole_energy_g_jet g u).tendsto_slope_zero
  rw [←(actual_hole_energy_g_jet g u).deriv] at T
  have V:=(actual_fixedRapidity_coupling_jet C G (k:=k)).tendsto_slope_zero
  have U:=T.add (V.mul J)
  change Tendsto _ _ (𝓝 (deriv (fun a=>scalarHoleEnergy a u) g+
    (-(deriv (fun a=>holeMomentum a u) g)/pChord g u u)*eChord g u u)) at U
  rw [show deriv (fun a=>scalarHoleEnergy a u) g+
      (-(deriv (fun a=>holeMomentum a u) g)/pChord g u u)*eChord g u u=
      deriv (fun a=>scalarHoleEnergy a u) g-eChord g u u*deriv (fun a=>holeMomentum a u) g/pChord g u u by ring] at U
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply U.congr
  intro h
  let a:=g+h
  let v:=fixedPhysicalRapidity k a
  change h⁻¹*(scalarHoleEnergy a u-scalarHoleEnergy g u)+
    (h⁻¹*(v-u))*eChord a u v=h⁻¹*(scalarHoleEnergy a v-scalarHoleEnergy g u)
  have S:=actual_eChord a u v
  linear_combination -h⁻¹*S

theorem weak_finite_g_physical_spectral_response:
    ∃ d:ℝ,0<d∧∀g∈Metric.ball (0:ℝ) d,∀k:ℝ,
      holeMomentum g (fixedPhysicalRapidity k g)=k ∧
      HasDerivAt (fixedPhysicalRapidity k)
        (-(deriv (fun a=>holeMomentum a (fixedPhysicalRapidity k g)) g)/
          pChord g (fixedPhysicalRapidity k g) (fixedPhysicalRapidity k g)) g ∧
      HasDerivAt (fixedPhysicalEnergy k)
        (deriv (fun a=>scalarHoleEnergy a (fixedPhysicalRapidity k g)) g-
          eChord g (fixedPhysicalRapidity k g) (fixedPhysicalRapidity k g)*
            deriv (fun a=>holeMomentum a (fixedPhysicalRapidity k g)) g/
            pChord g (fixedPhysicalRapidity k g) (fixedPhysicalRapidity k g)) g:=by
  obtain ⟨d,D,H⟩:=actual_momentum_chart_ball
  refine ⟨d,D,?_⟩
  intro g G k
  have U:∀ᶠ a:ℝ in 𝓝 g,a∈Metric.ball (0:ℝ) d:=Metric.isOpen_ball.mem_nhds G
  have C:∀ᶠ a in 𝓝 g,momentumChart a:=U.mono H
  exact ⟨fixedRapidity_solves k g (H g G),actual_fixedRapidity_coupling_jet C (H g G),
    actual_fixed_momentum_energy_jet C (H g G)⟩

#print axioms weak_finite_g_physical_spectral_response
end AdS5CFT4.Perturbative.BES.Cusp
