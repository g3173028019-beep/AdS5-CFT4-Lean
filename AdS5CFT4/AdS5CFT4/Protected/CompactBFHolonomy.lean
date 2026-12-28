import AdS5CFT4.Protected.CompactBFRepresentative
import AdS5CFT4.Localization.BFRectangle

/-! Independent bridge to the actual finite-N clock/shift holonomy
proved in Localization. The already checked compact representative
coefficient N/(2π) comes from the measured ten-dimensional flux and
original dynamical two-form EOM/action normalization. Selection of a
single integral intersection dual pair and 2π compact periods is the
same global/zero-mode physical input as that independent quantization.
No claim that finite topological Hilbert space equals all IIB states. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.CompactBF
open Real Complex
open AdS5CFT4.Localization.BFRectangle

def derivedHolonomy(L G10 α gs u v:ℝ):ℂ:=Complex.exp (-Complex.I*Complex.ofReal (level L G10 α gs)*Complex.ofReal (loopIntegral u v))

theorem actual_D3_holonomy{L G10 α gs r:ℝ}(hL:0<L)(h10:0<G10)(hα:0<α)(hg:0<gs)(hr:0<r)(N:ℕ)
 (quantized:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)(u v:ℝ):
 derivedHolonomy L G10 α gs u v=holonomy N u v:=by
 unfold derivedHolonomy holonomy
 rw [actual_compact_level hL h10 hα hg hr N quantized iib]
 congr 1;push_cast;ring

theorem physical_D3_center_phase{L G10 α gs r:ℝ}(hL:0<L)(h10:0<G10)(hα:0<α)(hg:0<gs)(hr:0<r){N:ℕ}[NeZero N]
 (quantized:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)(a b:ℤ):
 derivedHolonomy L G10 α gs (2*π*a/N) (2*π*b/N)=ZMod.stdAddChar (((a*b:ℤ):ZMod N)):=by
 rw [actual_D3_holonomy hL h10 hα hg hr N quantized iib];exact phase a b
#print axioms physical_D3_center_phase
end AdS5CFT4.Protected.KK.ThreeForm.CompactBF
