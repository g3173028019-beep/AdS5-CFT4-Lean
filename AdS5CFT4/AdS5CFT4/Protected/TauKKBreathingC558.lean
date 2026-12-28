import AdS5CFT4.Protected.TauKKBreathingCanonical
import AdS5CFT4.Protected.GlobalScalarCubicExchangeContact
/-! Physical IIB example of the independent canonical AAB
contact-to-global-Fock bridge: the first nonzero scalar angular
mode (Δ=5) and the actual volume scalar (Δ=8). Only this
real-mode breathing exchange contribution is computed; no
full IIB two-particle eigenvalue is inferred. -/
noncomputable section
namespace AdS5CFT4.Protected.TauBreathing
open Real AdS5CFT4.Moduli AdS5CFT4.Moduli.VolumeWarp
open AdS5CFT4.Protected.GlobalCubicExchange

theorem actual_light_mass{L:ℝ}(hL:0<L):massSq L 0 1*L^2=5:=by
 unfold massSq
 norm_num
 field_simp

theorem actual_selected_dimensions{L Δ Q:ℝ}(hL:0<L)(hΔ:0<Δ)(hQ:0<Q):
 (Δ*(Δ-4)=massSq L 0 1*L^2 ∧
  Q*(Q-4)=deriv (deriv (phiPotential L)) 0*L^2)↔Δ=5∧Q=8:=by
 have H:deriv (deriv (phiPotential L)) 0*L^2=32:=by rw [(canonical_mass L).deriv];field_simp
 rw [actual_light_mass hL,H,heavy_Delta hQ]
 constructor
 · rintro ⟨A,B⟩
   have E:(Δ-5)*(Δ+1)=0:=by nlinarith
   exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right (by positivity)),B⟩
 · rintro ⟨rfl,rfl⟩;norm_num

theorem cubic_sq{L G5:ℝ}(hG:0<G5):
 cubic L G5 1^2=(1280/3)*π*G5/L^4:=by
 unfold cubic baseMass
 rw [mul_pow,mul_pow,breathingScale_sq hG]
 norm_num
 ring

theorem fixed_flux_cubic{gs α L G10 G5 r:ℝ}
 (hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)
 {N:ℕ}(hN:0<N)
 (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)
 (eh:EHZeroModeMatches L G10 G5):
 cubic L G5 1^2*L=(640/3)*π^2/(N:ℝ)^2:=by
 have F:=D3_five_newton_factor hg ha hL h10 h5 hr N quantized iib eh
 have n:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 have J:G5=π*L^3/(2*(N:ℝ)^2):=by
   apply (eq_div_iff (by positivity: (2*(N:ℝ)^2)≠0)).mpr
   field_simp [h5.ne'] at F
   linarith
 rw [cubic_sq h5,J]
 field_simp [hL.ne',n]
 ring

theorem measured_C558_s_channel{L G5:ℝ}{N:ℕ}(hL:0<L)(hN:0<N)
 (H:cubic L G5 1^2*L=(640/3)*π^2/(N:ℝ)^2):
 selectedSecondOrder L 5 (by norm_num) (cubic L G5 1)=5/(21*(N:ℝ)^2) ∧
 (unitC L 5 (by norm_num) (cubic L G5 1))^2=5/(84*(N:ℝ)^2):=by
 have R:selectedSecondOrder L 5 (by norm_num) (cubic L G5 1)=5/(21*(N:ℝ)^2):=by
   rw [actual_selected_second_order hL,H]
   field_simp [Real.pi_ne_zero,show (N:ℝ)≠0 by exact_mod_cast hN.ne']
   ring
 have C:=actual_selected_OPE_square hL (by norm_num:3≤(5:ℝ)) (cubic L G5 1)
 rw [R] at C
 norm_num at C
 refine ⟨R,?_⟩
 calc _=(5/(21*(N:ℝ)^2))/4:=by linarith
   _=_:=by simp only [div_eq_mul_inv,mul_inv_rev];ring

#print axioms actual_selected_dimensions
#print axioms fixed_flux_cubic
#print axioms measured_C558_s_channel
end AdS5CFT4.Protected.TauBreathing
