import AdS5CFT4.Moduli.D3Newton
import AdS5CFT4.Moduli.D3BlackThermal
/-! Constant string/strict Einstein frame relation at fixed
boundary coordinates/temperature. The physical frame input
is g_E=gs^(−1/2)g_S, written σ^4 gs=1, with κ_E²=σ⁸κ_S²
for the normalization of the same ten-dimensional metric
rescaling. Neither the charge nor temperature is rescaled. -/
noncomputable section
namespace AdS5CFT4.Gauge.ModularBlack
open Real Matrix AdS5CFT4.Moduli AdS5CFT4.Moduli.Black
def frameLapse(σ L H r:ℝ):ℝ:=lapse (σ*L) (σ^2*H) (σ^2*r)
theorem actual_lapse_rescale {σ L H r:ℝ}(hs:0<σ)(hL:0<L)(hr:0<r):
    frameLapse σ L H r=σ^2*lapse L H r:=by
  unfold frameLapse lapse
  field_simp [hs.ne',hL.ne',hr.ne'] <;>ring
/-- Lorentzian static coordinate bilinear form, written in
the actual radial/external orthonormal angular frame. This
uses the full 10d product including the round sphere. -/
def metricBilinear(L H r:ℝ)(t u:ℝ)(x:Fin 3→ℝ)(v:Fin 5→ℝ):ℝ:=
    -(lapse L H r)*t^2+u^2/lapse L H r+(r/L)^2*(∑i:Fin 3,(x i)^2)+L^2*(∑i:Fin 5,(v i)^2)
theorem actual_frame_pullback {σ L H r:ℝ}(hs:0<σ)(hL:0<L)(hH:0<H)(hr:H<r)
    (t u:ℝ)(x:Fin 3→ℝ)(v:Fin 5→ℝ):
    metricBilinear (σ*L) (σ^2*H) (σ^2*r) t (σ^2*u) x v=
      σ^2*metricBilinear L H r t u x v:=by
  have R:=lt_trans hH hr
  have F:lapse L H r≠0:=by
    have P:0<lapse L H r:=by
      unfold lapse;apply div_pos _ (by positivity);apply sub_pos.mpr
      apply (div_lt_iff₀ (sq_pos_of_pos R)).mpr
      have P:=pow_lt_pow_left₀ hr hH.le (by decide:4≠0)
      nlinarith only [P]
    exact P.ne'
  unfold metricBilinear
  rw [show lapse (σ*L) (σ^2*H) (σ^2*r)=σ^2*lapse L H r from actual_lapse_rescale hs hL R]
  field_simp [F,hs.ne',hL.ne'] <;>ring
theorem fixed_temperature {σ L H:ℝ}(hs:0<σ)(hL:0<L):
    hawkingT (σ*L) (σ^2*H)=hawkingT L H:=by
  unfold hawkingT
  field_simp [hs.ne',hL.ne']
theorem strict_E_flux {gs α σ L r:ℝ}(hg:0<gs)(hs:0<σ)(hr:0<r)(N:ℕ)
    (frame:σ^4*gs=1)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N):
    (σ*L)^4=4*π*(N:ℝ)*α^2:=by
  have A:=(quantized_flux_iff_charge hg hr 1 (L^4) N).mp flux
  rw [mul_pow,A]
  linear_combination 4*π*α^2*(N:ℝ)*frame
theorem actual_strict_E_newton {σ L G10 G5:ℝ}(hs:0<σ)(hL:0<L)(h10:0<G10)(h5:0<G5)
    (match0:EHZeroModeMatches L G10 G5):
    EHZeroModeMatches (σ*L) (σ^8*G10) (σ^3*G5) :=by
  apply (EHZeroMode_iff_newton (mul_pos hs hL) (by positivity) (by positivity)).mpr
  rw [(EHZeroMode_iff_newton hL h10 h5).mp match0]
  field_simp [hs.ne',pi_ne_zero,hL.ne'] <;>ring
theorem physical_E_dictionary {gs α σ L G10 G5 r:ℝ}(hg:0<gs)(hα:0<α)(hs:0<σ)(hL:0<L)
    (h10:0<G10)(h5:0<G5)(hr:0<r)(N:ℕ)
    (frame:σ^4*gs=1)(flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G5):
    (σ*L)^4=4*π*(N:ℝ)*α^2 ∧
    16*π*(σ^8*G10)=(2*π)^7*α^4 ∧
    π*(σ*L)^3/(8*(σ^3*G5))=(N:ℝ)^2/4:=by
  have A:=D3_five_newton_factor hg hα hL h10 h5 hr N flux iib red
  refine ⟨strict_E_flux hg hs hr N frame flux,?_,?_⟩
  · calc
      _=σ^8*(16*π*G10):=by ring
      _=σ^8*((2*π)^7*gs^2*α^4):=by rw [iib]
      _=(2*π)^7*α^4*(σ^4*gs)^2:=by ring
      _=_:=by rw [frame];ring
  · rw [←A]
    field_simp [hs.ne',h5.ne'] <;>ring
#print axioms actual_frame_pullback
#print axioms physical_E_dictionary
end AdS5CFT4.Gauge.ModularBlack
