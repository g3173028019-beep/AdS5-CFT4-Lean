import AdS5CFT4.Protected.BoundaryTTTwoPole
import AdS5CFT4.Moduli.D3Newton

/-! Selected actual D3 normalization of the dynamical boundary
TT coefficient. Distinguish classical L³/G from finite quantum
SU(N). The phase structure is exact for the retained quadratic
EH + Weyl² + vacuum correlator kernel, not for arbitrary higher
local derivatives or all interacting gravitational degrees. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryTT
open Real

theorem physical_D3_TT_log{gs α L G10 G5 r:ℝ}(hg:0<gs)(hα:0<α)(hL:0<L)
    (h10:0<G10)(h5:0<G5)(hr:0<r)(N:ℕ)
    (quantized:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (reduced:Moduli.EHZeroModeMatches L G10 G5):
      cTT L G5=(N:ℝ)^2/(32*π^2):=by
  have H:=Moduli.D3_five_newton_factor hg hα hL h10 h5 hr N quantized iib reduced
  calc
    cTT L G5 = (π*L^3/(8*G5))/(8*π^2) := by unfold cTT κ;field_simp [pi_ne_zero,h5.ne'] <;>ring
    _ = _ := by rw [H,div_div];congr 1;ring

def inverseTT(ρ C Λ q:ℝ):ℝ:=q^2*poleKernel ρ C Λ q
lemma inverseTT_jet(ρ C Λ q:ℝ)(hΛ:0<Λ)(hq:0<q):
  HasDerivAt (inverseTT ρ C Λ) (2*q*poleKernel ρ C Λ q+q^2*(C*q*(2*log (q/Λ)+1))) q:=by
  convert (hasDerivAt_pow 2 q).mul (actual_pole_derivative ρ C Λ q hΛ hq) using 1
  · rfl
  · ring

theorem simple_pole_derivative(ρ C Λ q:ℝ)(hC:0<C)(hΛ:0<Λ)(hq:0<q)(hzero:poleKernel ρ C Λ q=0):
    (q<criticalMomentum Λ→ deriv (inverseTT ρ C Λ) q<0) ∧
    (criticalMomentum Λ<q→0<deriv (inverseTT ρ C Λ) q):=by
  rw [(inverseTT_jet ρ C Λ q hΛ hq).deriv,hzero,mul_zero,zero_add,←(actual_pole_derivative ρ C Λ q hΛ hq).deriv]
  exact ⟨fun h=>mul_neg_of_pos_of_neg (sq_pos_of_pos hq) (derivative_below ρ C Λ q hC hΛ hq h),
    fun h=>mul_pos (sq_pos_of_pos hq) (derivative_above ρ C Λ q hC hΛ h)⟩
#print axioms physical_D3_TT_log
#print axioms simple_pole_derivative
end AdS5CFT4.Protected.BoundaryTT
