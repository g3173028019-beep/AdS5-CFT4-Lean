import AdS5CFT4.Gauge.AxionPlasmaFlux
/-! Sign of the running dilaton follows from the actual positive
axion scalar source. Under the regular horizon and zero UV dilaton
source, it is strictly negative everywhere at finite exterior depth
for nonzero real spatial axion gradient. No phase-stability or
existence theorem for the full family is implied. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real Set Filter AdS5CFT4.Gauge.MagneticHot
open scoped Topology
theorem dil_flux_strict {L a:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell L m φ a)(b:Boundary m φ)(an:a≠0):
    StrictMonoOn (dilFlux m φ) (Ici 0):=by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro r rp
    change 0≤r at rp
    rcases rp.eq_or_lt with E|P
    · subst r;exact (flux_at_horizon b).1.continuousWithinAt
    · exact (h.dilaton r P).continuousAt.continuousWithinAt
  · intro r rp
    rw [interior_Ici] at rp
    rw [(h.dilaton r rp).deriv]
    obtain ⟨n,z,w⟩:=h.reg.positive r rp
    unfold volume4 axMass
    exact mul_pos (mul_pos (mul_pos n z) (sq_pos_of_pos w))
      (div_pos (mul_pos (exp_pos _) (sq_pos_of_ne_zero an)) (sq_pos_of_pos z))
theorem dil_derivative_positive {L a r:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell L m φ a)(b:Boundary m φ)(an:a≠0)(rp:0<r):
    0<deriv φ r:=by
  have E:=dil_flux_strict h b an (show (0:ℝ)∈Ici 0 by change (0:ℝ)≤0; exact le_rfl) (show r∈Ici 0 from rp.le) rp
  rw [(flux_at_horizon b).2.1] at E
  unfold dilFlux at E
  obtain ⟨n,z,w⟩:=h.reg.positive r rp
  have P:0<volume4 m r:=by unfold volume4;positivity
  exact pos_of_mul_pos_right E P.le
theorem dil_strict {L a:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell L m φ a)(b:Boundary m φ)(an:a≠0):
    StrictMonoOn φ (Ici 0):=by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro r rp
    change 0≤r at rp
    rcases rp.eq_or_lt with E|P
    · subst r;exact b.scalarHorizon.continuousAt.continuousWithinAt
    · exact ((h.reg.jets r P).2.2.2.continuousAt).continuousWithinAt
  · intro r rp
    rw [interior_Ici] at rp
    exact dil_derivative_positive h b an rp
theorem dil_negative {L a r:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell L m φ a)(b:Boundary m φ)(an:a≠0)(rp:0≤r):
    φ r<0:=by
  have M:=dil_strict h b an
  have Q:φ r<φ (r+1):=M rp (by linarith:0≤r+1) (by linarith)
  have E:∀ᶠ s in atTop,φ (r+1)≤φ s:=(eventually_ge_atTop (r+1)).mono fun s sp=>
    M.monotoneOn (by linarith:0≤r+1) (by linarith:0≤s) sp
  exact Q.trans_le (ge_of_tendsto b.dilUV E)
theorem viscosity_shape_strict {L a:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell L m φ a)(b:Boundary m φ)(an:a≠0):
    0<(m.w 0/m.z 0)^2 ∧ (m.w 0/m.z 0)^2<1:=by
  rw [exact_horizon_ratio h b]
  exact ⟨exp_pos _, exp_lt_one_iff.mpr (dil_negative h b an le_rfl)⟩
#print axioms dil_derivative_positive
#print axioms dil_negative
#print axioms viscosity_shape_strict
end AdS5CFT4.Gauge.AxionPlasma
