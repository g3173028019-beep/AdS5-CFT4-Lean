import AdS5CFT4.Moduli.LocalizedTangherliniThermo
import AdS5CFT4.Moduli.D3PhaseBoundary
/-! At the same independently flux-normalized L,N compare the
uniform S⁵-smeared global AdS₅ black hole (energy above vacuum) to
the flat ten-dimensional small-horizon comparator. Neither the
localized AdS₅×S⁵ solution nor its mass is supplied. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
open Real
open AdS5CFT4.Moduli
open AdS5CFT4.Moduli.Global (areaEntropy excessEnergy horizon_entropy excess_energy_eq)

def epsilon5(x:ℝ):ℝ:=3/4*x^2*(1+x^2)
def entropy5(x:ℝ):ℝ:=π*x^3
def epsilon10(y:ℝ):ℝ:=32/(105*π)*y^7
def entropy10(y:ℝ):ℝ:=16/105*y^8

theorem actual_newton_units {gs α L G10 G5 r:ℝ}(gp:0<gs)(ap:0<α)(lp:0<L)(g10:0<G10)(g5:0<G5)(rp:0<r)
    {N:ℕ}(np:0<N)(flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G5):
    G5=π*L^3/(2*(N:ℝ)^2) ∧ G10=π^4*L^8/(2*(N:ℝ)^2):=by
  have Np:0<(N:ℝ):=by exact_mod_cast np
  have h:=D3_five_newton_factor gp ap lp g10 g5 rp N flux iib red
  have e:G5=π*L^3/(2*(N:ℝ)^2):=by
    apply (eq_div_iff (by positivity : 2*(N:ℝ)^2≠0)).mpr
    field_simp [g5.ne'] at h
    linarith
  have d: G5=G10/(π^3*L^5):=(EHZeroMode_iff_newton lp g10 g5).mp red
  refine ⟨e,?_⟩
  rw [e] at d
  field_simp [lp.ne',Np.ne',pi_ne_zero] at d ⊢
  linear_combination -d
theorem uniform_actual_units {L G5 x N:ℝ}(lp:0<L)(np:0<N)(xp:0<x)
    (g5:G5=π*L^3/(2*N^2)):
    excessEnergy L G5 (L*x)*L/N^2=epsilon5 x∧
    areaEntropy G5 (L*x)/N^2=entropy5 x:=by
  have g:0<G5:=by rw [g5];positivity
  rw [excess_energy_eq lp g (mul_pos lp xp),horizon_entropy (mul_pos lp xp)]
  unfold AdS5CFT4.Moduli.Global.mass epsilon5 entropy5
  rw [g5]
  constructor <;>field_simp [lp.ne',np.ne',pi_ne_zero] <;>ring
theorem local_actual_units {L G10 y N:ℝ}(lp:0<L)(np:0<N)(yp:0<y)
    (g10:G10=π^4*L^8/(2*N^2)):
    flatMass G10 (L*y)*L/N^2=epsilon10 y∧entropy G10 (L*y)/N^2=entropy10 y:=by
  unfold flatMass entropy epsilon10 entropy10
  rw [measured_horizonArea (mul_pos lp yp),omega8_exact,g10]
  constructor <;>field_simp [lp.ne',np.ne',pi_ne_zero] <;>ring

#print axioms actual_newton_units
#print axioms uniform_actual_units
#print axioms local_actual_units
end AdS5CFT4.Moduli.Localized
