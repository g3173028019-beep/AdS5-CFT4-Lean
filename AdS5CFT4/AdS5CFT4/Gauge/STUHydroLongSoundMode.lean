import AdS5CFT4.Gauge.STUHydroLongSound
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Real Complex Matrix AdS5CFT4.Moduli.STU

theorem actual_hydro_sound_mode{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i){s k:ℂ}(kn:k≠0)(S:hydroSoundPoly Q G h s k=0):
    ∃e v:ℂ,∃n:HCV,e≠0∧hydroEnergyWard Q G h s k e v=0∧hydroMomentumWard Q G h s k e v=0∧∀i,hydroChargeWard Q G h s k e v n i=0:=by
  let w:ℂ:=hydroEnthalpy Q G h
  let g:ℂ:=((4*hydroViscosity Q G h/3:ℝ):ℂ)
  have w0:w≠0:=ofReal_ne_zero.mpr (hydro_enthalpy_pos gp hp qp).ne'
  let e:ℂ:=Complex.I*k*w
  let v:ℂ:=-s
  let n:HCV:=fun i=>(boundaryDensity Q 1 G h i/hydroEnthalpy Q G h:ℝ)*e
  have E:hydroEnergyWard Q G h s k e v=0:=by unfold hydroEnergyWard e v w;ring
  have C:hydroShiftC Q G h e n=0:=by funext i;unfold hydroShiftC n;simp
  have G0:(hydroSoundCoeff Q G h:ℂ)=g/w:=by unfold hydroSoundCoeff g w;push_cast;ring
  unfold hydroSoundPoly at S;rw [G0] at S
  have P:w*s^2+g*k^2*s+w*k^2/3=0:=by
    calc
      _=w*(s^2+g/w*k^2*s+k^2/3):=by field_simp [w0] <;>ring
      _=0:=by rw [S,mul_zero]
  have M:hydroMomentumWard Q G h s k e v=0:=by
    change w*s*(-s)+Complex.I*k*(Complex.I*k*w)/3+g*k^2*(-s)=0
    linear_combination -P+(w*k^2/3)*Complex.I_sq
  have N:∀i:Fin 3,hydroDiffusionWard Q G h s k e n i=0:=by intro i;unfold hydroDiffusionWard;rw [C,mulVec_zero];simp
  have F:∀i:Fin 3,hydroChargeWard Q G h s k e v n i=0:=((actual_hydro_longitudinal_equivalence gp hp qp s k e v n).mpr ⟨E,M,N⟩).2.2
  exact ⟨e,v,n,mul_ne_zero (mul_ne_zero Complex.I_ne_zero kn) w0,E,M,F⟩
#print axioms actual_hydro_sound_mode
end AdS5CFT4.Gauge.STUIncoherent
