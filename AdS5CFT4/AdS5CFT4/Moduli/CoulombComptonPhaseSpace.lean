import AdS5CFT4.Moduli.CoulombComptonLab
/-! Real final-state recoil energy and exact on-shell radial Jacobian
for the selected scalar lab Compton process. The standard Lorentz
invariant two-body phase space and delta reduction are stated tree
scattering inputs; the root and Jacobian are computed from the actual
massive dispersion, not assigned to a desired cross section. -/
noncomputable section
namespace AdS5CFT4.Moduli.ScalarPhoton
open Real Filter Set
open scoped Topology

def finalEnergy(M ω θ y:ℝ):ℝ:=sqrt (M^2+ω^2+y^2-2*ω*y*cos θ)
def energyResidual(M ω θ y:ℝ):ℝ:=M+ω-y-finalEnergy M ω θ y

theorem final_energy_positive {M ω y:ℝ}(Mp:0<M)(wp:0<ω)(yp:0≤y)(θ:ℝ):
    0<M^2+ω^2+y^2-2*ω*y*cos θ:=by
  have h:0≤2*ω*y*(1-cos θ):=mul_nonneg (mul_nonneg (by positivity) yp) (sub_nonneg.mpr (cos_le_one θ))
  nlinarith [sq_pos_of_pos Mp,sq_nonneg (ω-y)]

theorem recoil_le {M ω:ℝ}(Mp:0<M)(wp:0<ω)(θ:ℝ):recoil M ω θ≤ω:=by
  have h:0<M+ω*(1-cos θ):=add_pos_of_pos_of_nonneg Mp (mul_nonneg wp.le (sub_nonneg.mpr (cos_le_one θ)))
  unfold recoil
  apply (div_le_iff₀ h).mpr
  nlinarith [mul_nonneg (sq_nonneg ω) (sub_nonneg.mpr (cos_le_one θ))]

theorem physical_final_energy {M ω:ℝ}(Mp:0<M)(wp:0<ω)(θ:ℝ):
    finalEnergy M ω θ (recoil M ω θ)=M+ω-recoil M ω θ ∧
    energyResidual M ω θ (recoil M ω θ)=0:=by
  have rp:=recoil_positive Mp wp θ
  have le:=recoil_le Mp wp θ
  have p:0<M+ω-recoil M ω θ:=by linarith
  have E:finalEnergy M ω θ (recoil M ω θ)=M+ω-recoil M ω θ:=by
    unfold finalEnergy
    apply (sqrt_eq_iff_eq_sq (final_energy_positive Mp wp rp.le θ).le p.le).mpr
    linear_combination -2*(physical_recoil Mp wp θ)
  exact ⟨E,by unfold energyResidual;rw [E];ring⟩

theorem actual_final_energy_jet {M ω y:ℝ}(Mp:0<M)(wp:0<ω)(yp:0≤y)(θ:ℝ):
    HasDerivAt (finalEnergy M ω θ) ((y-ω*cos θ)/finalEnergy M ω θ y) y:=by
  have p:=final_energy_positive Mp wp yp θ
  have J:=(((hasDerivAt_pow 2 y).const_add (M^2+ω^2)).sub
    (((hasDerivAt_id y).const_mul (2*ω)).mul_const (cos θ))).sqrt p.ne'
  apply J.congr_deriv
  unfold finalEnergy
  norm_num;field_simp [(sqrt_pos.mpr p).ne'] <;>ring

theorem true_energy_root_jet {M ω:ℝ}(Mp:0<M)(wp:0<ω)(θ:ℝ):
    HasDerivAt (energyResidual M ω θ)
      (-(M+ω*(1-cos θ))/finalEnergy M ω θ (recoil M ω θ)) (recoil M ω θ):=by
  have rp:=recoil_positive Mp wp θ
  have p:=final_energy_positive Mp wp rp.le θ
  have E:=physical_final_energy Mp wp θ
  have J:=((hasDerivAt_const (recoil M ω θ) (M+ω)).sub (hasDerivAt_id (recoil M ω θ))).sub
    (actual_final_energy_jet Mp wp rp.le θ)
  apply J.congr_deriv
  have q:0<finalEnergy M ω θ (recoil M ω θ):=sqrt_pos.mpr p
  field_simp [q.ne']
  rw [E.1]
  ring

theorem unique_positive_root {M ω y:ℝ}(Mp:0<M)(wp:0<ω)(yp:0<y)(θ:ℝ)
    (h:energyResidual M ω θ y=0):
    y=recoil M ω θ:=by
  have f:finalEnergy M ω θ y=M+ω-y:=by unfold energyResidual at h;linarith
  have p:=final_energy_positive Mp wp yp.le θ
  have E:finalEnergy M ω θ y^2=M^2+ω^2+y^2-2*ω*y*cos θ:=sq_sqrt p.le
  rw [f] at E
  have d:0<M+ω*(1-cos θ):=add_pos_of_pos_of_nonneg Mp (mul_nonneg wp.le (sub_nonneg.mpr (cos_le_one θ)))
  unfold recoil
  apply (eq_div_iff d.ne').mpr
  nlinarith only [E]

/-- Lorentz-invariant tree phase space gives the radial expression
at the on-shell root: incoming flux 4Mω, spatial delta removes the
massive spatial integral, remaining radial factor y/E_f and inverse
absolute derivative of the energy constraint. -/
def phaseSpaceLab(e M ω θ:ℝ):ℝ:=
    polarAverage e M ω θ/(64*Real.pi^2*M*ω)*
      (recoil M ω θ/finalEnergy M ω θ (recoil M ω θ))/
      |deriv (energyResidual M ω θ) (recoil M ω θ)|

theorem actual_lab_phase_space {M ω:ℝ}(Mp:0<M)(wp:0<ω)(e θ:ℝ):
    phaseSpaceLab e M ω θ=
      (recoil M ω θ/ω)^2*e^4/(32*Real.pi^2*M^2)*(1+cos θ^2):=by
  have rp:=recoil_positive Mp wp θ
  have h:=add_pos_of_pos_of_nonneg Mp (mul_nonneg wp.le (sub_nonneg.mpr (cos_le_one θ)))
  have p:0<finalEnergy M ω θ (recoil M ω θ):=sqrt_pos.mpr (final_energy_positive Mp wp rp.le θ)
  unfold phaseSpaceLab
  rw [actual_average,(true_energy_root_jet Mp wp θ).deriv,
      abs_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos h) p)]
  rw [neg_div,neg_neg,mul_div_assoc]
  have E:(recoil M ω θ/finalEnergy M ω θ (recoil M ω θ))/( (M+ω*(1-cos θ))/finalEnergy M ω θ (recoil M ω θ))=
      recoil M ω θ/(M+ω*(1-cos θ)):=by
    field_simp [p.ne',h.ne']
  rw [E]
  unfold recoil
  field_simp [Mp.ne',wp.ne',pi_ne_zero,h.ne'] <;>ring

#print axioms physical_final_energy
#print axioms true_energy_root_jet
#print axioms unique_positive_root
#print axioms actual_lab_phase_space
end AdS5CFT4.Moduli.ScalarPhoton
