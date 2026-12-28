import AdS5CFT4.Protected.TauKKGlobalContact
/-! Absolute selected sigma-model ground contact with original
five-form flux/N normalization, in dimensionless global time.
The diagonal charged contact is one piece of the full IIB
first-order two-particle Hamiltonian, not its eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
open Real AdS5CFT4.Moduli

theorem quantized_selected_ground{gs α L G10 G5 r:ℝ}
 (hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)
 {N:ℕ}(hN:0<N)(k:ℕ)(hk:0<k)
 (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)
 (eh:EHZeroModeMatches L G10 G5):
 groundShift 1 (dimensionlessPref L G10) k=
 -2*((k:ℝ)+1)*((k:ℝ)+2)^3*((k:ℝ)+3)/((N:ℝ)^2*(2*k+1)*(2*k+7)):=by
 have H:=quantized_pref hg ha hL h10 h5 hr N quantized iib eh
 rw [selected_ground_shift (by norm_num:0<(1:ℝ)),fixed_flux_coupling hN H]
 have E:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 norm_num
 field_simp [E,Real.pi_ne_zero,show 2*(k:ℝ)+1≠0 by positivity,show 2*(k:ℝ)+7≠0 by positivity]
 ring

#print axioms quantized_selected_ground
end AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
