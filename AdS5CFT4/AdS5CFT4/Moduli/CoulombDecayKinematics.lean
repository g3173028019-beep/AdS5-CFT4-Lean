import AdS5CFT4.Moduli.CoulombDecayMass
/-! True positive-energy Lorentz dispersion in the rest frame with
opposite daughter momenta. The color-charge allowed W split cannot
be a positive-phase-space decay of the initial elementary W. -/
noncomputable section
namespace AdS5CFT4.Moduli.StaticForce
open Real

abbrev RestSpace:=EuclideanSpace ℝ (Fin 3)

def energy(m p:ℝ):ℝ:=sqrt (m^2+p^2)

theorem energy_pos {m:ℝ}(mp:0<m)(p:ℝ):0<energy m p:=
  sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos mp) (sq_nonneg _))

theorem lorentz_shell(m p:ℝ):energy m p^2-p^2=m^2:=by
  unfold energy
  rw [sq_sqrt (by positivity)]
  ring
theorem energy_lower {m:ℝ}(mp:0≤m)(p:ℝ):m≤energy m p:=by
  calc
    m=sqrt (m^2):=(sqrt_sq mp).symm
    _≤_:=sqrt_le_sqrt (by nlinarith)

theorem energy_zero {m:ℝ}(mp:0≤m):energy m 0=m:=by simp [energy,sqrt_sq mp]

theorem energy_at_mass_iff {m:ℝ}(mp:0≤m)(p:ℝ):energy m p=m ↔ p=0:=by
  constructor
  · intro E
    have S:=lorentz_shell m p
    rw [E] at S
    nlinarith
  · rintro rfl
    exact energy_zero mp

def totalEnergy(m n p:ℝ):ℝ:=energy m p+energy n p

theorem positive_two_body_threshold {M m n p:ℝ}(mp:0≤m)(np:0≤n)
    (E:M=totalEnergy m n p):
    m+n≤M:=by
  rw [E,totalEnergy]
  exact add_le_add (energy_lower mp p) (energy_lower np p)

theorem exact_threshold_momentum {M m n p:ℝ}(mp:0≤m)(np:0≤n)
    (E:M=totalEnergy m n p)(h:M≤m+n):M=m+n ∧ p=0:=by
  have e:=le_antisymm h (positive_two_body_threshold mp np E)
  refine ⟨e,?_⟩
  have l1:=energy_lower mp p
  have l2:=energy_lower np p
  rw [e,totalEnergy] at E
  exact (energy_at_mass_iff mp p).mp (by linarith)

theorem physical_root_mass_pos {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N){a b:Fin N}
    (h:point x a≠point x b):0<physicalMass g x a b:=by
  rw [norm_point_mass gp]
  exact mul_pos gp (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm))

/-- The physical rest-frame total three-momentum is literally p+(-p).
For each nonzero massive pair its positive energies are the unique
positive roots of the two Lorentz mass-shell equations. -/
theorem actual_rest_channel {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N){a b c:Fin N}
    (ab:point x a≠point x b)(bc:point x b≠point x c)(p:RestSpace)
    (conservation:physicalMass g x a c=
      energy (physicalMass g x a b) ‖p‖+energy (physicalMass g x b c) ‖(-p)‖):
    p=0 ∧ between (point x a) (point x b) (point x c) :=by
  have mp:=physical_root_mass_pos gp x ab
  have np:=physical_root_mass_pos gp x bc
  rw [norm_neg] at conservation
  have E:=exact_threshold_momentum mp.le np.le conservation (mass_triangle gp x a b c)
  exact ⟨norm_eq_zero.mp E.2,(mass_equality_iff_segment gp x ab bc).mp E.1⟩

theorem at_segment_rest_channel {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N){a b c:Fin N}
    (ab:point x a≠point x b)(bc:point x b≠point x c)
    (B:between (point x a) (point x b) (point x c)):
    physicalMass g x a c=
      energy (physicalMass g x a b) ‖(0:RestSpace)‖+
        energy (physicalMass g x b c) ‖-(0:RestSpace)‖:=by
  simp only [norm_zero,neg_zero,energy_zero (physical_root_mass_pos gp x ab).le,
    energy_zero (physical_root_mass_pos gp x bc).le]
  exact (mass_equality_iff_segment gp x ab bc).mpr B

#print axioms lorentz_shell
#print axioms exact_threshold_momentum
#print axioms actual_rest_channel
#print axioms at_segment_rest_channel
end AdS5CFT4.Moduli.StaticForce
