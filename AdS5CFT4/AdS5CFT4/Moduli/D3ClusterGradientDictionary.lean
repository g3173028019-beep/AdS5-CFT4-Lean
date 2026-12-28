import AdS5CFT4.Moduli.D3ProbeGeneralQuartic

/-! Physical scalar normalization of the full four-derivative DBI on the
same finite source configuration. The actual multi-centre H determines
the coefficient; no new non-renormalization statement for an arbitrary
six-scalar quantum operator is inserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeGrad
open Matrix Finset Filter Set
open scoped BigOperators Topology
open Multi
open CoulombDilaton (η sign)

theorem gradGram_scale(k:ℝ)(p:Grad):
    gradGram (k • p)=k^2 • gradGram p:=by
  rw [gradGram,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [pow_two]
  rfl

theorem gradMixed_scale(k:ℝ)(p:Grad):
    gradMixed (k • p)=k^2 • gradMixed p:=by
  rw [gradMixed,gradGram_scale,Matrix.mul_smul]
  rfl

theorem invariant_scale(k:ℝ)(p:Grad):
    quarticInvariant (k • p)=k^4*quarticInvariant p:=by
  unfold quarticInvariant
  rw [gradMixed_scale,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.trace_smul,Matrix.trace_smul]
  simp only [smul_eq_mul]
  ring

theorem all_scalar_gradient_dictionary {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(reg:∀i,p≠v i)(D:Grad):
    Tendsto (fun s:ℝ=>(gradLagrangian (Probe4.tension3 gs α) (probeH gs α m v p) s (stringScale α • D)-
       gradLagrangian (Probe4.tension3 gs α) 1 s (stringScale α • D))/s^4) (𝓝[≠]0)
       (𝓝 ((∑i:Fin K,(m i:ℝ)/(16*Real.pi^2*(rootM p (v i))^4))*quarticInvariant D)):=by
  have L:=interacting_gradient_quartic (probeH_pos gp (α:=α) m v p)
    (Probe4.tension3 gs α) (stringScale α • D)
  convert L using 2
  rw [invariant_scale,←physical_probe_coeff gp ap m v p reg]
  ring

#print axioms invariant_scale
#print axioms all_scalar_gradient_dictionary
end AdS5CFT4.Moduli.ProbeGrad
