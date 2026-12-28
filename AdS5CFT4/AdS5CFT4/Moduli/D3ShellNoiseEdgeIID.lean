import AdS5CFT4.Moduli.D3ShellNoiseEdgeDivergence
/-! Exact finite-N extension of the shell endpoint: the independent
sample mean is integrable and normalized, but any one summand forces
a divergent second moment, even after division by finite N. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell.Noise
open Real Set MeasureTheory Filter ProbabilityTheory Finset
open scoped ENNReal Topology BigOperators
set_option maxHeartbeats 400000

theorem edge_sample_mean {N:ℕ}(Np:0<N)(u:D3Transverse)(un:‖u‖=1):
    Integrable (sampleMean N 1 u) (ensemble N) ∧
    (∫ω,sampleMean N 1 u ω ∂ensemble N)=1:=by
  obtain ⟨I,E⟩:=edge_mean_finite u un
  have H(i:Fin N):Integrable (fun ω:Fin N→FiveSphere=>unitGreen 1 u (ω i)) (ensemble N):=
    (coordinate_preserves N i).integrable_comp_of_integrable I
  have J:Integrable (sampleSum N 1 u) (ensemble N):=integrable_finsetSum univ (fun i _=>H i)
  refine ⟨J.const_mul _,?_⟩
  have m(i:Fin N):(∫ω,unitGreen 1 u (ω i) ∂ensemble N)=1:=by
    have M:AEStronglyMeasurable (unitGreen 1 u) (Measure.map (fun ω:Fin N→FiveSphere=>ω i) (ensemble N)):=by
      rw [(coordinate_preserves N i).map_eq]
      exact I.aestronglyMeasurable
    have z:=integral_map (coordinate_preserves N i).measurable.aemeasurable M
    rw [(coordinate_preserves N i).map_eq] at z
    exact z.symm.trans E
  unfold sampleMean sampleSum
  rw [integral_const_mul,integral_finsetSum univ (fun i _=>H i)]
  simp_rw [m]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast Np.ne')

theorem edge_sample_second_top {N:ℕ}(Np:0<N)(u:D3Transverse)(un:‖u‖=1):
    (∫⁻ω,ENNReal.ofReal ((sampleMean N 1 u ω)^2) ∂ensemble N)=⊤:=by
  let i:Fin N:=⟨0,Np⟩
  let q:ℝ:=(N:ℝ)⁻¹
  have qp:0<q:=inv_pos.mpr (by exact_mod_cast Np)
  have m:Measurable (fun z:FiveSphere=>ENNReal.ofReal ((unitGreen 1 u z)^2)):=
    ((unit_meas u 1).pow_const _).ennreal_ofReal
  have E:(∫⁻ω,ENNReal.ofReal ((unitGreen 1 u (ω i))^2) ∂ensemble N)=⊤:=by
    have H:=lintegral_map (μ:=ensemble N) m (coordinate_preserves N i).measurable
    rw [(coordinate_preserves N i).map_eq,sphere_second_top u un] at H
    exact H.symm
  have H(ω:Fin N→FiveSphere):
      ENNReal.ofReal (q^2)*ENNReal.ofReal ((unitGreen 1 u (ω i))^2)≤
        ENNReal.ofReal ((sampleMean N 1 u ω)^2):=by
    rw [←ENNReal.ofReal_mul (sq_nonneg q)]
    apply ENNReal.ofReal_le_ofReal
    have pos(j:Fin N):0≤unitGreen 1 u (ω j):=by unfold unitGreen;positivity
    have lo:unitGreen 1 u (ω i)≤sampleSum N 1 u ω:=by
      unfold sampleSum
      exact single_le_sum (fun j _=>pos j) (mem_univ i)
    have A:=mul_le_mul_of_nonneg_left lo qp.le
    change q*unitGreen 1 u (ω i)≤sampleMean N 1 u ω at A
    rw [←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg qp.le (pos i)) A 2
  have L:=lintegral_mono (μ:=ensemble N) H
  have M:Measurable (fun ω:Fin N→FiveSphere=>ENNReal.ofReal ((unitGreen 1 u (ω i))^2)):=m.comp (coordinate_preserves N i).measurable
  rw [lintegral_const_mul _ M,E,ENNReal.mul_top ((ENNReal.ofReal_pos.mpr (sq_pos_of_pos qp)).ne')] at L
  exact top_unique L

theorem edge_sample_evariance_top {N:ℕ}(Np:0<N)(u:D3Transverse)(un:‖u‖=1):
    evariance (sampleMean N 1 u) (ensemble N)=⊤:=by
  have I:Integrable (sampleMean N 1 u) (ensemble N):=(edge_sample_mean Np u un).1
  apply evariance_eq_top I.aestronglyMeasurable
  intro H
  have N0:0≤ᵐ[ensemble N] fun ω=>(sampleMean N 1 u ω)^2:=ae_of_all _ (fun _=>sq_nonneg _)
  have E: (∫⁻ω,ENNReal.ofReal ((sampleMean N 1 u ω)^2) ∂ensemble N)<⊤:=
    (hasFiniteIntegral_iff_ofReal N0).mp H.integrable_sq.hasFiniteIntegral
  rw [edge_sample_second_top Np u un] at E
  exact (lt_irrefl _ E)

#print axioms edge_sample_mean
#print axioms edge_sample_second_top
#print axioms edge_sample_evariance_top
end AdS5CFT4.Moduli.Multi.Shell.Noise
