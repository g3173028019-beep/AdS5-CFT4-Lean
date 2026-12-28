import AdS5CFT4.Gauge.STUHydroLongWard
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Real Complex Matrix AdS5CFT4.Moduli.STU

def hydroPhase(s k:ℂ)(t z:ℝ):ℂ:=Complex.exp (s*(t:ℂ)+Complex.I*k*(z:ℂ))
theorem hydro_phase_t(s k:ℂ)(t z:ℝ):HasDerivAt (fun t=>hydroPhase s k t z) (s*hydroPhase s k t z) t:=by
  have H:=(((hasDerivAt_id' t).ofReal_comp.const_mul s).add_const (Complex.I*k*(z:ℂ))).cexp
  simpa [hydroPhase,mul_comm] using H
theorem hydro_phase_z(s k:ℂ)(t z:ℝ):HasDerivAt (fun z=>hydroPhase s k t z) (Complex.I*k*hydroPhase s k t z) z:=by
  have H:=(((hasDerivAt_id' z).ofReal_comp.const_mul (Complex.I*k)).const_add (s*(t:ℂ))).cexp
  simpa [hydroPhase,mul_comm,mul_assoc,mul_left_comm] using H

theorem hydro_energy_wave(Q:Charge)(G h:ℝ)(s k e v:ℂ)(t z:ℝ):
    deriv (fun t=>hydroPhase s k t z*e) t+deriv (fun z=>hydroPhase s k t z*(hydroEnthalpy Q G h*v)) z=
      hydroPhase s k t z*hydroEnergyWard Q G h s k e v:=by
  rw [((hydro_phase_t s k t z).mul_const e).deriv,((hydro_phase_z s k t z).mul_const _).deriv]
  unfold hydroEnergyWard;ring

theorem hydro_momentum_wave(Q:Charge)(G h:ℝ)(s k e v:ℂ)(t z:ℝ):
    deriv (fun t=>hydroPhase s k t z*(hydroEnthalpy Q G h*v)) t+
      deriv (fun z=>hydroPhase s k t z*(e/3-(4*hydroViscosity Q G h/3:ℝ)*Complex.I*k*v)) z=
      hydroPhase s k t z*hydroMomentumWard Q G h s k e v:=by
  rw [((hydro_phase_t s k t z).mul_const _).deriv,((hydro_phase_z s k t z).mul_const _).deriv]
  unfold hydroMomentumWard
  linear_combination (norm:=ring) -(4*hydroViscosity Q G h/3:ℝ)*k^2*v*hydroPhase s k t z*Complex.I_sq

theorem hydro_charge_wave(Q:Charge)(G h:ℝ)(s k e v:ℂ)(n:HCV)(t z:ℝ)(i:Fin 3):
    deriv (fun t=>hydroPhase s k t z*n i) t+
      deriv (fun z=>hydroPhase s k t z*((boundaryDensity Q 1 G h i:ℂ)*v-Complex.I*k*(hydroDComplex Q G h *ᵥ hydroShiftC Q G h e n) i)) z=
      hydroPhase s k t z*hydroChargeWard Q G h s k e v n i:=by
  rw [((hydro_phase_t s k t z).mul_const _).deriv,((hydro_phase_z s k t z).mul_const _).deriv]
  unfold hydroChargeWard
  linear_combination (norm:=ring) -k^2*(hydroDComplex Q G h *ᵥ hydroShiftC Q G h e n) i*hydroPhase s k t z*Complex.I_sq
#print axioms hydro_energy_wave
#print axioms hydro_momentum_wave
#print axioms hydro_charge_wave
end AdS5CFT4.Gauge.STUIncoherent
