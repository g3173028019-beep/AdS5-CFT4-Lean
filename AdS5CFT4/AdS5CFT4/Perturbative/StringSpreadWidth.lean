import AdS5CFT4.Perturbative.StringSpreadModes
import AdS5CFT4.Perturbative.ReggeEikonalTail

/-! The actual finite-M free oscillator characteristic function gives
a measured Gaussian momentum damping, with width α' H_M/2. Its
logarithmic growth is derived from the true harmonic sum. Identifying
the experimental mode cutoff M with the scattering-energy resolution
is a separate physics input, not inferred from the finite oscillator
system or the exact fixed-transfer amplitude. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StringSpread
open Real Filter
open AdS5CFT4.Perturbative.ReggeEikonal (Q8 greenMomentum heatOsc)
open scoped Topology RealInnerProductSpace

theorem harmonic_log_ratio:
    Tendsto (fun M:ℕ=>(harmonic M:ℝ)/log (M:ℝ)) atTop (𝓝 1):=by
  have L:=Real.tendsto_harmonic_sub_log
  have V:Tendsto (fun M:ℕ=>(log (M:ℝ))⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have H:= (L.mul V).add_const 1
  apply (show Tendsto (fun M:ℕ=>((harmonic M:ℝ)-log (M:ℝ))*(log (M:ℝ))⁻¹+1) atTop (𝓝 1) from by simpa using H).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with M hm
  have hM:1<(M:ℝ):=by exact_mod_cast (show 1<M by omega)
  field_simp [(Real.log_pos hM).ne']
  <;>ring

theorem width_log_ratio(α:ℝ):
    Tendsto (fun M:ℕ=>spreadWidth M α/log (M:ℝ)) atTop (𝓝 (α/2)):=by
  have H:Tendsto (fun M:ℕ=>α/2*((harmonic M:ℝ)/log (M:ℝ))) atTop (𝓝 (α/2)):=by
    simpa using harmonic_log_ratio.const_mul (α/2)
  exact H.congr (fun M=>by unfold spreadWidth;ring)

theorem width_energy_conditional {S:ℕ→ℝ}(α:ℝ)
    (H:Tendsto (fun M:ℕ=>log (M:ℝ)/log (S M)) atTop (𝓝 1))
    (L:Tendsto S atTop atTop):
    Tendsto (fun M:ℕ=>spreadWidth M α/log (S M)) atTop (𝓝 (α/2)):=by
  have T: Tendsto (fun M:ℕ=>(spreadWidth M α/log (M:ℝ))*(log (M:ℝ)/log (S M))) atTop (𝓝 (α/2)):=by
    simpa using (width_log_ratio α).mul H
  apply T.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ),L.eventually_gt_atTop 1] with M hm hs
  have hM:1<(M:ℝ):=by exact_mod_cast (show 1<M by omega)
  field_simp [(Real.log_pos hM).ne',(Real.log_pos hs).ne'] <;> ring

theorem oscillator_Fourier_matches (M:ℕ){α:ℝ}(ha:0≤α)(q:Q8):
    spreadChar M α (fun i=>q i)=(Real.exp (-spreadWidth M α*‖q‖^2):ℝ):=by
  rw [spread_characteristic M ha]
  unfold beamNormSq
  rw [EuclideanSpace.real_norm_sq_eq]

/-- Multiplying the actual finite-M quadrature characteristic function
by the transverse massless pole produces exactly the Gaussian-smeared
Fourier kernel when a=α'H_M/2. No claim about an all-mode UV limit
without physical resolution or about full string interactions. -/
theorem literal_smearing_match (M:ℕ){α:ℝ}(ha:0≤α)(b q:Q8):
    spreadChar M α (fun i=>q i)*Complex.exp (Complex.I*(⟪b,q⟫:ℂ))/(‖q‖:ℂ)^2=
      greenMomentum (spreadWidth M α) b q:=by
  rw [oscillator_Fourier_matches M ha,greenMomentum,heatOsc]
  push_cast
  rw [←Complex.exp_add]

#print axioms harmonic_log_ratio
#print axioms width_log_ratio
#print axioms width_energy_conditional
#print axioms literal_smearing_match
end AdS5CFT4.Perturbative.StringSpread
