import AdS5CFT4.Gauge.TTTTangentialVertex
import AdS5CFT4.Gauge.TTTRadialADM
import AdS5CFT4.Moduli.D3Newton
/-! Universal zero-mode 5d Einstein self-cubic core from the genuine
FG metric and its actual local jets. The radial representative uses
the standard EH+GH ADM split, tangential representative the original
Gamma-Gamma expression modulo tangential divergence. Here the radial
counterterm removal is explicit. The physical sign of Euclidean
action is minus the displayed EH density; no Witten exchange or
complete boundary 3pt coefficient is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.GravitonCubic
open Matrix Real Filter
open scoped Topology BigOperators

def reducedEH (L z t:ℝ)(H R:M)(D:I→M):ℝ:=
  radialADM L z t H R+6*L^3*deriv (boundaryWeight H R z t) z+
    L^3/z^3*actualGammaGamma H D t

theorem actual_EH_factor {L z t:ℝ}(Lp:0<L)(zp:0<z)(H R:M)(D:I→M)(hp:0<(metric H t).det):
    reducedEH L z t H R D=L^3/z^3*t^2*(radialFactor H R t+tangentFactor H D t):=by
  unfold reducedEH
  rw [actual_removed_boundary Lp zp H R hp,exact_gammaGamma_scaling]
  unfold radialAction
  ring

def quadraticVertex (H R:M)(D:I→M):ℝ:=-(R*R).trace/4+tangentFactor H D 0
def cubicVertex (H R:M)(D:I→M):ℝ:=((H*R)*R).trace/2+tangentCubic H D

theorem local_EH_cubic {L z:ℝ}(Lp:0<L)(zp:0<z)(H R:M)(D:I→M)(h0:H.trace=0)(r0:R.trace=0):
    Tendsto (fun t:ℝ=>(reducedEH L z t H R D-L^3/z^3*t^2*quadraticVertex H R D)/t^3)
      (𝓝[≠] 0) (𝓝 (L^3/z^3*cubicVertex H R D)):=by
  let A:=fun t:ℝ=>radialFactor H R t+tangentFactor H D t
  have J:HasDerivAt A (cubicVertex H R D) 0:=
    (actual_radial_cubic H R h0 r0).fun_add (actual_tangent_cubic H D h0)
  have U:=J.tendsto_slope_zero
  have E:Tendsto (fun t:ℝ=>L^3/z^3*(t⁻¹*(A (0+t)-A 0))) (𝓝[≠] 0)
    (𝓝 (L^3/z^3*cubicVertex H R D)):=tendsto_const_nhds.mul U
  have E0:A 0=quadraticVertex H R D:=by unfold A quadraticVertex;rw [radial_quadratic H R r0]
  apply E.congr'
  filter_upwards [ (positive_det_near H).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)] with t ht tn
  have tn0:t≠0:=tn
  rw [actual_EH_factor Lp zp H R D ht,zero_add,E0]
  unfold A
  field_simp [tn0,zp.ne'] <;>ring

theorem from_D3_prefactor {gs α L G10 G5 r:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)(hG:0<G5)(hr:0<r)
    (N:ℕ)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (reduced:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
    L^3/(16*π*G5)=(N:ℝ)^2/(8*π^2):=by
  have J:=AdS5CFT4.Moduli.D3_five_newton_factor hg ha hl ht hG hr N flux iib reduced
  calc
    L^3/(16*π*G5)=(π*L^3/(8*G5))/(2*π^2):=by field_simp [Real.pi_ne_zero,hG.ne'];ring
    _=(N:ℝ)^2/(8*π^2):=by rw [J];ring

#print axioms actual_EH_factor
#print axioms local_EH_cubic
#print axioms from_D3_prefactor
end AdS5CFT4.Gauge.GravitonCubic
