import AdS5CFT4.Moduli.SpatialCircleAction
import AdS5CFT4.Moduli.D3BoundaryFluid
/-! Same asymptotic Euclidean β×ℓ×ℝ² torus: two smooth neutral
nine/ten-dimensional IIB-product ancestors with a five-dimensional
Einstein cigar (either the Euclidean thermal cycle or the spatial
circle contracts). This leaf compares only the two verified homogeneous
classical saddles, not all topologies/inhomogeneous phases. Antiperiodic
spin structure on both contractible cycles is the physical input.
No claim of a quantum phase transition at finite N. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle
open Real Filter Set
open scoped Topology

def capRadius(L period:ℝ):ℝ:=π*L^2/period

theorem cap_radius_pos {L period:ℝ}(lp:0<L)(pp:0<period):0<capRadius L period:=by
  unfold capRadius;positivity

theorem actual_regular_period {L period H:ℝ}(lp:0<L)(pp:0<period)(hp:0<H):
    Tendsto (fun s=>Black.circumference L H period s/Black.properRadius L H s)
      (𝓝[>] 0) (𝓝 (2*π)) ↔ H=capRadius L period:=by
  rw [smooth_space_period lp hp]
  unfold capRadius
  constructor <;> intro h <;> field_simp [pp.ne',hp.ne'] at h ⊢ <;> linarith

/-- Both renormalized actions per βℓV₂ read the same cap action,
evaluated at the different radii chosen by smoothness. -/
def blackFree(L G β:ℝ):ℝ:=fineAction L G (capRadius L β)
def solitonFree(L G ℓ:ℝ):ℝ:=fineAction L G (capRadius L ℓ)

theorem black_action_real {L G β:ℝ}(lp:0<L)(gp:0<G)(bp:0<β):
    Tendsto (regulatedAction L G (capRadius L β)) atTop (𝓝 (blackFree L G β)):=
  action_uv lp (cap_radius_pos lp bp) gp

theorem soliton_action_real {L G ℓ:ℝ}(lp:0<L)(gp:0<G)(sp:0<ℓ):
    Tendsto (regulatedAction L G (capRadius L ℓ)) atTop (𝓝 (solitonFree L G ℓ)):=
  action_uv lp (cap_radius_pos lp sp) gp

theorem thermal_separation {L G β ℓ:ℝ}(lp:0<L)(gp:0<G)(bp:0<β)(sp:0<ℓ):
    (blackFree L G β<solitonFree L G ℓ ↔ β<ℓ) ∧
    (blackFree L G β=solitonFree L G ℓ ↔ β=ℓ) ∧
    (solitonFree L G ℓ<blackFree L G β ↔ ℓ<β):=by
  let k:=π^3*L^3/(16*G)
  have kp:0<k:=by unfold k;positivity
  have f (t:ℝ)(tp:0<t):blackFree L G t= -k/t^4:=by
    unfold blackFree fineAction capRadius k
    field_simp [lp.ne',gp.ne',tp.ne',pi_ne_zero] <;>ring
  have g:solitonFree L G ℓ= -k/ℓ^4:=f ℓ sp
  rw [f β bp,g]
  constructor
  · rw [neg_div,neg_div,neg_lt_neg_iff,div_lt_div_iff₀ (by positivity) (by positivity),
      mul_lt_mul_iff_of_pos_left kp]
    exact (pow_lt_pow_iff_left₀ bp.le sp.le (by decide:4≠0))
  constructor
  · rw [neg_div,neg_div,neg_inj,div_eq_div_iff (by positivity : β^4≠0) (by positivity : ℓ^4≠0),
      mul_right_inj' kp.ne']
    exact (pow_left_inj₀ sp.le bp.le (by decide:4≠0)).trans eq_comm
  · rw [neg_div,neg_div,neg_lt_neg_iff,div_lt_div_iff₀ (by positivity) (by positivity),
      mul_lt_mul_iff_of_pos_left kp]
    exact pow_lt_pow_iff_left₀ sp.le bp.le (by decide:4≠0)

def freeAtT(L G T:ℝ):ℝ:=blackFree L G (1/T)
def criticalT(ℓ:ℝ):ℝ:=1/ℓ

theorem Tc {L G T ℓ:ℝ}(lp:0<L)(gp:0<G)(tp:0<T)(sp:0<ℓ):
    (freeAtT L G T<solitonFree L G ℓ ↔ criticalT ℓ<T) ∧
    (freeAtT L G T=solitonFree L G ℓ ↔ T=criticalT ℓ):=by
  rw [freeAtT,(thermal_separation lp gp (by positivity:0<1/T) sp).1,
    (thermal_separation lp gp (by positivity:0<1/T) sp).2.1]
  unfold criticalT
  constructor
  · exact one_div_lt tp sp
  · constructor
    · intro e
      field_simp [tp.ne',sp.ne'] at e ⊢
      linarith
    · intro e
      rw [e,one_div_div]
      simp

/-- D3 flux fixes the absolutely normalized competing free energies.
Here β and ℓ are boundary lengths in the same conformal metric. -/
theorem D3_free_energies {gs α L G10 G5 r β ℓ:ℝ}
    (hg:0<gs)(ha:0<α)(lp:0<L)(h10:0<G10)(gp:0<G5)(rp:0<r)(bp:0<β)(sp:0<ℓ)
    (N:ℕ)(flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G5):
    blackFree L G5 β= -π^2*(N:ℝ)^2/(8*β^4) ∧
    solitonFree L G5 ℓ= -π^2*(N:ℝ)^2/(8*ℓ^4):=by
  have h:=D3_five_newton_factor hg ha lp h10 gp rp N flux iib red
  have E (t:ℝ)(tp:0<t):fineAction L G5 (capRadius L t)= -π^2*(N:ℝ)^2/(8*t^4):=by
    calc
      fineAction L G5 (capRadius L t)= -(π^2/(2*t^4))*(π*L^3/(8*G5)):=by
        unfold fineAction capRadius
        field_simp [gp.ne',lp.ne',tp.ne',pi_ne_zero];ring
      _=_:=by rw [h];ring
  exact ⟨E β bp,E ℓ sp⟩

theorem thermal_entropy_from_action {L G T:ℝ}(lp:0<L)(gp:0<G)(tp:0<T):
    -deriv (freeAtT L G) T=Black.horizonEntropy L (π*L^2*T) G:=by
  have e:(freeAtT L G)=ᶠ[𝓝 T] (fun t:ℝ=> -π^3*L^3/(16*G)*t^4):=by
    filter_upwards [eventually_gt_nhds tp] with t ht
    unfold freeAtT blackFree fineAction capRadius
    field_simp [lp.ne',gp.ne',ht.ne',pi_ne_zero] <;>ring
  rw [e.deriv_eq,Black.horizon_entropy_exact lp (by positivity)]
  simp
  field_simp [lp.ne',gp.ne']
  <;>ring

/-- Soliton has no thermal cap; its classical action/F is independent of
T, hence entropy is zero in this saddle. No extrapolation to quantum. -/
theorem soliton_classical_entropy (L G ℓ T:ℝ):
    -deriv (fun _ : ℝ=>solitonFree L G ℓ) T=0:=by simp

theorem latent_heat_density {gs α L G10 G5 r ℓ:ℝ}
    (hg:0<gs)(ha:0<α)(lp:0<L)(h10:0<G10)(gp:0<G5)(rp:0<r)(sp:0<ℓ)
    (N:ℕ)(flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G5):
    criticalT ℓ*(-deriv (freeAtT L G5) (criticalT ℓ))=π^2*(N:ℝ)^2/(2*ℓ^4):=by
  have tp:0<criticalT ℓ:=by unfold criticalT;positivity
  rw [thermal_entropy_from_action lp gp tp,Black.D3_horizon_entropy hg ha lp h10 gp
    (show 0<π*L^2*criticalT ℓ by positivity) rp N flux iib red]
  unfold criticalT Black.hawkingT
  field_simp [sp.ne',lp.ne',pi_ne_zero]
  <;>ring

#print axioms actual_regular_period
#print axioms thermal_separation
#print axioms D3_free_energies
#print axioms latent_heat_density
end AdS5CFT4.Moduli.SpatialCircle
