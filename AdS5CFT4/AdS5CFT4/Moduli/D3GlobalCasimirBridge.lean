import AdS5CFT4.Moduli.D3GlobalCasimirUV
import AdS5CFT4.Moduli.D3GlobalFiniteCounterterm
import AdS5CFT4.Moduli.SphereCasimirTrace
/-! Holographic global-cylinder ordinary vacuum energy versus an independent
free adjoint spectral energy. The comparison fixes the counterterm scheme;
relative black-hole energy is invariant under a common finite shift.
No arbitrary-coupling nonrenormalization statement is inferred. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.Casimir
open Real Filter Set
open scoped Topology

def shiftedEnergy(L m G c:ℝ):ℝ:=absoluteEnergy L m G+finiteEnergy c L

theorem common_scheme_shift {L G:ℝ}(lp:0<L)(gp:0<G)(m c:ℝ):
    shiftedEnergy L m G c=3*π*L^2/(32*G)+3*π*m/(8*G)+72*π^2*c/L:=by
  rw [shiftedEnergy,absolute_energy_actual lp gp,finite_energy_exact lp]

theorem common_scheme_relative {L H G:ℝ}(lp:0<L)(hp:0<H)(gp:0<G)(c:ℝ):
    shiftedEnergy L (Global.mass L H) G c-shiftedEnergy L 0 G c=Global.excessEnergy L G H:=by
  unfold shiftedEnergy
  rw [add_sub_add_right_eq_sub,absolute_relative_match lp hp gp]

theorem actual_D3_vacuum {gs α L G10 G5 r:ℝ}(hg:0<gs)(ha:0<α)(lp:0<L)(g10p:0<G10)(g5p:0<G5)(rp:0<r)(N:ℕ)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G5):
    absoluteEnergy L 0 G5=3*(N:ℝ)^2/(16*L):=by
  rw [vacuum_energy_actual lp g5p]
  have h:=D3_five_newton_factor hg ha lp g10p g5p rp N flux iib red
  field_simp [lp.ne',g5p.ne'] at h ⊢
  nlinarith only [h]

theorem ordinary_Casimir_bridge {gs α L G10 G5 r:ℝ}(hg:0<gs)(ha:0<α)(lp:0<L)(g10p:0<G10)(g5p:0<G5)(rp:0<r)(N:ℕ)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G5):
    Tendsto (Letters.regulatedEnergy L ((N:ℝ)^2)) (𝓝[>] 0) (𝓝 (absoluteEnergy L 0 G5))∧
    Tendsto (Letters.regulatedEnergy L ((N:ℝ)^2-1)) (𝓝[>] 0) (𝓝 (absoluteEnergy L 0 G5-3/(16*L))):=by
  rw [actual_D3_vacuum hg ha lp g10p g5p rp N flux iib red]
  refine ⟨Letters.free_vacuum_energy lp _,?_⟩
  convert Letters.free_vacuum_energy lp ((N:ℝ)^2-1) using 1
  ring
#print axioms common_scheme_relative
#print axioms ordinary_Casimir_bridge
end AdS5CFT4.Moduli.Global.Casimir
