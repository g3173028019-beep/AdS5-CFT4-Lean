import AdS5CFT4.Gauge.ThermalPhoninoEFT
/-! The two physical first-order supercurrent Fourier branches,
with the independently measured neutral thermal Kubo coefficient.
This is the specified boundary hydrodynamic model, not existence
of the complete longitudinal gravitational retarded pole. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalPhonino
open ThermalGravitino (D32 Ds physical_phonino_diffusion)
open AdS5CFT4.Moduli.Black (hawkingT)
def physicalFrequency(L H k:ℝ)(s:ℂ):ℂ:=
  s*(k:ℂ)/3-Complex.I*(2*Real.sqrt 2/(9*Real.pi*hawkingT L H):ℝ)*(k:ℂ)^2
theorem actual_physical_branch {L H G:ℝ}(hl:0<L)(hh:0<H)(hg:0<G)(k:ℝ)
    {s:ℂ}(hs:s^2=1)(ω:ℂ):
    continuity (1/3) (D32 L H G:ℂ) ω k (helicity s)=0 ↔
        ω=physicalFrequency L H k s:=by
  rw [continuity_eigen_value hs]
  unfold physicalFrequency
  have R:(2/3:ℂ)*(D32 L H G:ℂ)=
      (2*Real.sqrt 2/(9*Real.pi*hawkingT L H):ℝ):=by
    have E:(2/3:ℝ)*D32 L H G=2*Real.sqrt 2/(9*Real.pi*hawkingT L H):=
      physical_phonino_diffusion hl hh hg
    have X:=congrArg Complex.ofReal E
    simpa [Complex.ofReal_mul,Complex.ofReal_div] using X
  rw [←R]
  congr 1
  ring
theorem opposite_nonzero_branches {L H G:ℝ}(hl:0<L)(hh:0<H)(hg:0<G)(k:ℝ):
    (helicity 1≠0 ∧ continuity (1/3) (D32 L H G:ℂ)
        (physicalFrequency L H k 1) k (helicity 1)=0) ∧
    (helicity (-1)≠0 ∧ continuity (1/3) (D32 L H G:ℂ)
        (physicalFrequency L H k (-1)) k (helicity (-1))=0):=
  ⟨⟨helicity_nonzero _,(actual_physical_branch hl hh hg k (by norm_num) _).mpr rfl⟩,
   ⟨helicity_nonzero _,(actual_physical_branch hl hh hg k (by norm_num) _).mpr rfl⟩⟩
#print axioms actual_physical_branch
#print axioms opposite_nonzero_branches
end AdS5CFT4.Gauge.ThermalPhonino
