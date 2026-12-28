import AdS5CFT4.Moduli.CoulombShearHessianRead
/-! Transfer the actual six-direction derivative readout to the
independently normalized classical D3 harmonic function with fixed
source positions. This is a local noncollision statement in the
canonical probe Cartan coordinates. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShear
open CoulombThreshold StaticForce MultiPhoton Real Finset Filter
open scoped BigOperators Topology

def movedWarpRead {N:ℕ}(α g gs h:ℝ)(x:Positions (N+1))(v:RealSix)(t:ℝ):ℝ:=
 multiWarp h (fun j:Fin N=>centerD3 α g x j.succ) (fun _=>d3Charge gs α 1)
  (centerD3 α g (probeShift x v t) 0)-h

theorem actual_moved_warp {N:ℕ}{α g gs:ℝ}(ap:0<α)(gp:0<g)(h:ℝ)
 (x:Positions (N+1))(v:RealSix)(t:ℝ)(P:∀j:Fin N,0<shiftedSq (probeD x j) v t)
 (B:RootPair (N+1)→FullScalarFrame):
 movedWarpRead α g gs h x v t=(12096*gs/(π*α^2))*probeShearInverse g (probeShift x v t) B:=by
 have E(j:Fin N):centerD3 α g (probeShift x v t) j.succ=centerD3 α g x j.succ:=by
  unfold centerD3
  congr 1
  funext I
  simp [probeShift,Fin.succ_ne_zero]
 have J:=actual_warp_from_shear (gs:=gs) ap gp (probeShift x v t)
  (shifted_sep x v t P) B h
 simp_rw [E] at J
 exact J

theorem actual_moved_warp_jet {N:ℕ}{α g gs:ℝ}(ap:0<α)(gp:0<g)(h:ℝ)
 (x:Positions (N+1))(v:RealSix)(t:ℝ)(P:∀j:Fin N,0<shiftedSq (probeD x j) v t)
 (B:RootPair (N+1)→FullScalarFrame):
 HasDerivAt (movedWarpRead α g gs h x v) ((12096*gs/(π*α^2))*sumInvD g x v t) t:=by
 have J:=(actual_shifted_shear_jet gp x v t P (fun _=>B)).const_mul (12096*gs/(π*α^2))
 apply J.congr_of_eventuallyEq
 filter_upwards [shifted_positive_near x v t P] with s hs
 exact actual_moved_warp ap gp h x v s hs B

theorem actual_moved_warp_second {N:ℕ}{α g gs:ℝ}(ap:0<α)(gp:0<g)(h:ℝ)
 (x:Positions (N+1))(v:RealSix)(sep:∀j:Fin N,probeD x j≠0)
 (B:RootPair (N+1)→FullScalarFrame):
 HasDerivAt (deriv (movedWarpRead α g gs h x v)) ((12096*gs/(π*α^2))*sumInvDD g x v 0) 0:=by
 have P(j:Fin N):0<shiftedSq (probeD x j) v 0:=by rw [shiftedSq_zero];exact mass_pos (sep j)
 have H:HasDerivAt (sumInvD g x v) (sumInvDD g x v 0) 0:=
  (HasDerivAt.fun_sum (fun j (_:j∈Finset.univ)=>invWD_jet gp (probeD x j) v (P j))).const_mul _
 apply (H.const_mul (12096*gs/(π*α^2))).congr_of_eventuallyEq
 filter_upwards [shifted_positive_near x v 0 P] with s hs
 exact (actual_moved_warp_jet ap gp h x v s hs B).deriv

theorem actual_warp_harmonic_read {N:ℕ}{α g gs:ℝ}(ap:0<α)(gp:0<g)(h:ℝ)
 (x:Positions (N+1))(sep:∀j:Fin N,probeD x j≠0)
 (B:RootPair (N+1)→FullScalarFrame):
 (∑i:Fin 6,deriv (deriv (movedWarpRead α g gs h x (scalarAxis i))) 0)=0:=by
 simp_rw [(actual_moved_warp_second ap gp h x _ sep B).deriv]
 unfold sumInvDD
 simp_rw [←mul_sum]
 rw [sum_comm]
 simp [six_axis_harmonic]

#print axioms actual_moved_warp_second
#print axioms actual_warp_harmonic_read
end AdS5CFT4.Moduli.CoulombShear
