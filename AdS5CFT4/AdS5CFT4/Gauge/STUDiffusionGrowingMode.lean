import AdS5CFT4.Gauge.STUDiffusionNegativeDirection
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Real AdS5CFT4.Moduli.STU
open scoped BigOperators

def hydroEnvelope(lam k t:ℝ):ℝ:=exp (-lam*k^2*t)
def hydroChargeMode(lam k:ℝ)(u:STUIncoherent.Vec)(t z:ℝ):STUIncoherent.Vec:=fun i=>hydroEnvelope lam k t*cos (k*z)*u i
def hydroBetaMode(Q:Charge)(G h lam k:ℝ)(u:STUIncoherent.Vec)(t z:ℝ):STUIncoherent.Vec:=susceptibility Q G h (hydroChargeMode lam k u t z)
def hydroCurrentMode(Q:Charge)(G h lam k:ℝ)(u:STUIncoherent.Vec)(t z:ℝ):STUIncoherent.Vec:=fun i=>k*hydroEnvelope lam k t*sin (k*z)*diffusion Q G h u i

theorem hydro_envelope_jet(lam k t:ℝ):HasDerivAt (hydroEnvelope lam k) (-lam*k^2*hydroEnvelope lam k t) t:=by
  exact (((hasDerivAt_id' t).const_mul (-lam*k^2)).exp).congr_deriv (by simp [hydroEnvelope];ring)
theorem hydro_cos_jet(k z:ℝ):HasDerivAt (fun z=>cos (k*z)) (-k*sin (k*z)) z:=by
  exact (((hasDerivAt_id' z).const_mul k).cos).congr_deriv (by ring)
theorem hydro_sin_jet(k z:ℝ):HasDerivAt (fun z=>sin (k*z)) (k*cos (k*z)) z:=by
  exact (((hasDerivAt_id' z).const_mul k).sin).congr_deriv (by ring)

theorem hydro_beta_read(Q:Charge)(G h lam k:ℝ)(u:STUIncoherent.Vec)(t z:ℝ):
    hydroBetaMode Q G h lam k u t z=fun i=>hydroEnvelope lam k t*cos (k*z)*susceptibility Q G h u i:=by
  change hydroForceLin Q G h ((hydroEnvelope lam k t*cos (k*z)) • u)=(hydroEnvelope lam k t*cos (k*z)) • hydroForceLin Q G h u
  rw [map_smul]

theorem hydro_charge_t(lam k:ℝ)(u:STUIncoherent.Vec)(t z:ℝ)(i:Fin 3):
    HasDerivAt (fun t=>hydroChargeMode lam k u t z i) (-lam*k^2*hydroEnvelope lam k t*cos (k*z)*u i) t:=by
  unfold hydroChargeMode
  exact (((hydro_envelope_jet lam k t).mul_const (cos (k*z))).mul_const (u i)).congr_deriv (by ring)
theorem hydro_beta_z(Q:Charge)(G h lam k:ℝ)(u:STUIncoherent.Vec)(t z:ℝ)(i:Fin 3):
    HasDerivAt (fun z=>hydroBetaMode Q G h lam k u t z i)
      (-k*hydroEnvelope lam k t*sin (k*z)*susceptibility Q G h u i) z:=by
  simp_rw [hydro_beta_read]
  exact (((hydro_cos_jet k z).const_mul (hydroEnvelope lam k t)).mul_const (susceptibility Q G h u i)).congr_deriv (by ring)

theorem hydro_current_z(Q:Charge)(G h lam k:ℝ)(u:STUIncoherent.Vec)(t z:ℝ)(i:Fin 3):
    HasDerivAt (fun z=>hydroCurrentMode Q G h lam k u t z i)
      (k^2*hydroEnvelope lam k t*cos (k*z)*diffusion Q G h u i) z:=by
  unfold hydroCurrentMode
  exact (((hydro_sin_jet k z).const_mul (k*hydroEnvelope lam k t)).mul_const (diffusion Q G h u i)).congr_deriv (by ring)

theorem hydro_reg_scale(Q:Charge)(G h r:ℝ)(a:STUIncoherent.Vec):applyReg Q G h (fun i=>r*a i)=fun i=>r*applyReg Q G h a i:=by
  funext i;unfold applyReg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _;ring

theorem actual_hydro_diffusion_constitutive(Q:Charge)(G h lam k:ℝ)(u:STUIncoherent.Vec)(t z:ℝ):
    hydroCurrentMode Q G h lam k u t z=fun i=> -Temp Q 1 h*applyReg Q G h (fun j=>deriv (fun z=>hydroBetaMode Q G h lam k u t z j) z) i:=by
  simp_rw [(hydro_beta_z Q G h lam k u t z _).deriv]
  rw [hydro_reg_scale]
  funext i;unfold hydroCurrentMode diffusion;ring

theorem actual_hydro_diffusion_conservation(Q:Charge)(G h lam k:ℝ)(u:STUIncoherent.Vec)(t z:ℝ)
    (eig:diffusion Q G h u=lam • u)(i:Fin 3):
    deriv (fun t=>hydroChargeMode lam k u t z i) t+deriv (fun z=>hydroCurrentMode Q G h lam k u t z i) z=0:=by
  rw [(hydro_charge_t lam k u t z i).deriv,(hydro_current_z Q G h lam k u t z i).deriv,eig]
  change _+k^2*hydroEnvelope lam k t*cos (k*z)*(lam*u i)=0
  ring

theorem hydro_mode_strict_growth{lam k:ℝ}(ln:lam<0)(kn:k≠0){u:STUIncoherent.Vec}(un:u≠0):
    ∃i:Fin 3,∀t>0,|u i| < |hydroChargeMode lam k u t 0 i|:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp un
  have ni:u i≠0:=hi
  refine ⟨i,fun t ht=>?_⟩
  unfold hydroChargeMode hydroEnvelope
  rw [mul_zero,Real.cos_zero,mul_one,abs_mul,abs_of_pos (Real.exp_pos _)]
  have E:1<exp (-lam*k^2*t):=Real.one_lt_exp_iff.mpr (mul_pos (mul_pos (neg_pos.mpr ln) (sq_pos_of_ne_zero kn)) ht)
  simpa only [one_mul] using mul_lt_mul_of_pos_right E (abs_pos.mpr ni)

theorem actual_two_charge_diffusion_instability{Q:Charge}{G h k:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q 1 h)
    (q0:h^2<Q 0)(q1:h^2<Q 1)(kn:k≠0):
    ∃lam:ℝ,lam<0∧∃u:STUIncoherent.Vec,u≠0∧
      (∀t z:ℝ,hydroCurrentMode Q G h lam k u t z=fun i=> -Temp Q 1 h*applyReg Q G h (fun j=>deriv (fun z=>hydroBetaMode Q G h lam k u t z j) z) i)∧
      (∀t z:ℝ,∀i:Fin 3,deriv (fun t=>hydroChargeMode lam k u t z i) t+deriv (fun z=>hydroCurrentMode Q G h lam k u t z i) z=0)∧
      (∃i:Fin 3,∀t>0,|u i| < |hydroChargeMode lam k u t 0 i|):=by
  obtain ⟨lam,ln,u,un,eig⟩:=physical_two_large_charges_growing_eigen gp hp qp tp q0 q1
  refine ⟨lam,ln,u,un,fun t z=>actual_hydro_diffusion_constitutive Q G h lam k u t z,fun t z i=>actual_hydro_diffusion_conservation Q G h lam k u t z eig i,hydro_mode_strict_growth ln kn un⟩
#print axioms actual_hydro_diffusion_constitutive
#print axioms actual_two_charge_diffusion_instability
end AdS5CFT4.Gauge.STUIncoherent
