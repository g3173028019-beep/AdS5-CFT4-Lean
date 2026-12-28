import AdS5CFT4.Gauge.CoulombDiskInertiaDictionary
import AdS5CFT4.Moduli.CoulombRSource
/-! Actual finite-color Goldstone quadratic source action (from the
independently verified rotated vacuum and Gauss-reduced tangent) read
with the same disk canonical coefficient. The nonlocal projected
tensor is the selected microscopic classical response, not an
assertion of full holographic real-time analytic continuation. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskInertia
open Real Matrix Filter
open AdS5CFT4.Moduli (Positions)
open AdS5CFT4.Moduli.CoulombR
open AdS5CFT4.Gauge.SO6 (plane)
open scoped Topology
theorem actual_disk_Rquadrature {N:ℕ}(g α a:ℝ)(Y:Positions N)
    (moment:∀i,colorMoment Y i=(N:ℝ)*diskMoment a i)
    (i j:Fin 6)(ij:i≠j)(k b:V):
    actualEnergy g (plane i j 1) (eigenvalues α Y) k b (optimalPhase k b)=
      effective ((N:ℝ)*(diskMoment a i+diskMoment a j)/(g^2*positionScale α^2)) k b:=by
  rw [actual_quadratic,actual_moment_inertia g α a Y moment i j ij]
  rfl
theorem actual_mixed_Rderivative {gs α L G10 G r a g:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)
    (hG:0<G)(hr:0<r)(N:ℕ)(Y:Positions N)(moment:∀i,colorMoment Y i=(N:ℝ)*diskMoment a i)
    (flux:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:Moduli.EHZeroModeMatches L G10 G)(c:g^2=2*π*gs)
    (i j:Fin 6)(hi:i.val<2)(hj:2 ≤ j.val){k:V}(hk:k≠0)(b d:V):
    HasDerivAt (fun t:ℝ=>actualEnergy g (plane i j 1) (eigenvalues α Y) k
        (fun m=>b m+t*d m) (optimalPhase k (fun m=>b m+t*d m)))
      (mixedMagnitude L a G*dot4 (transverse k b) d) 0:=by
  have ij:i≠j:=by intro e;have J:=congrArg Fin.val e;omega
  have C:inertia g (eigenvalues α Y) (plane i j 1) (plane i j 1)=mixedMagnitude L a G:=by
    rw [(actual_three_classes g α a Y moment).2.1 i j hi hj,actual_absolute_coefficient (a:=a) hg ha hl ht hG hr N flux iib red c]
  convert effective_derivative hk (mixedMagnitude L a G) b d using 1
  funext t
  rw [actual_quadratic,C]
  rfl
theorem actual_SO2_Rderivative {gs α L G10 G r a g:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)
    (hG:0<G)(hr:0<r)(N:ℕ)(Y:Positions N)(moment:∀i,colorMoment Y i=(N:ℝ)*diskMoment a i)
    (flux:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:Moduli.EHZeroModeMatches L G10 G)(c:g^2=2*π*gs)
    {k:V}(hk:k≠0)(b d:V):
    HasDerivAt (fun t:ℝ=>actualEnergy g (plane 0 1 1) (eigenvalues α Y) k
        (fun m=>b m+t*d m) (optimalPhase k (fun m=>b m+t*d m)))
      ((2*mixedMagnitude L a G)*dot4 (transverse k b) d) 0:=by
  have C:inertia g (eigenvalues α Y) (plane 0 1 1) (plane 0 1 1)=2*mixedMagnitude L a G:=by
    rw [(actual_three_classes g α a Y moment).1,actual_absolute_coefficient (a:=a) hg ha hl ht hG hr N flux iib red c]
    ring
  convert effective_derivative hk (2*mixedMagnitude L a G) b d using 1
  funext t
  rw [actual_quadratic,C]
  rfl
#print axioms actual_disk_Rquadrature
#print axioms actual_mixed_Rderivative
#print axioms actual_SO2_Rderivative
end AdS5CFT4.Gauge.CoulombDiskInertia
