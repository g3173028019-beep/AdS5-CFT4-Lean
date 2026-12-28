import AdS5CFT4.Moduli.KKWeylCutoff
import AdS5CFT4.Gauge.D3StressMatch
import AdS5CFT4.Moduli.D3GlobalCasimirBridge
/-! The classical curvature probes and five-form/EH reduction already
determine N²/4 without a quantum calibration. Add the independently
evaluated KK one-loop contribution in its explicitly stated prescription.
Compare to the original finite-dimensional traceless matrix-colour free
calculation, not an assumed interacting-anomaly identity. For cylinder
energy use the independently measured Brown–York and free oscillator
cutoff in their earlier common counterterm scheme.
This is the classical + selected one-loop comparison. It does NOT show
higher loops/string corrections vanish or construct all finite-N SYM. -/
noncomputable section
namespace AdS5CFT4.Moduli.KKWeyl
open AdS5CFT4.Gauge
open AdS5CFT4.Gauge.Einstein
open Real Filter Set
open scoped Topology

theorem classical_plus_KK_matches_free
    {gs α L G10 G5 r:ℝ}(hg:0<gs)(ha:0<α)(lp:0<L)(h10:0<G10)(g5p:0<G5)(rp:0<r)
    (N:ℕ)(Np:0<N)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G5)
    (a c:ℝ)(bS:FGJet (sectionRic sphereK))(bP:FGJet (sectionRic cylinderK))
    (sph:anomaly a c (sectionRiemSq sphereK) (sectionRic sphereK)=logResponse L G5 bS)
    (prod:anomaly a c (sectionRiemSq cylinderK) (sectionRic cylinderK)=logResponse L G5 bP)
    (n:ℕ):
    a+(subtracted aPlus (1/4) n:ℝ)=(Anomaly.freeA (Anomaly.adjointDim N):ℝ) ∧
    c+(subtracted cPlus (1/4) n:ℝ)=(Anomaly.freeC (Anomaly.adjointDim N):ℝ) ∧
    a+(subtracted aPlus (1/4) n:ℝ)=((N:ℝ)^2-1)/4 ∧
    c+(subtracted cPlus (1/4) n:ℝ)=((N:ℝ)^2-1)/4 :=by
  obtain ⟨as₀,cs₀,-,-,-⟩:=HolographicStress.flux_to_stress hg ha lp h10 g5p rp N Np
    flux iib red a c bS bP sph prod
  have fa:(Anomaly.freeA (Anomaly.adjointDim N):ℝ)=((N:ℝ)^2-1)/4:=by
    exact_mod_cast ((Anomaly.r_current_matches_free (Anomaly.adjointDim N)).1.symm.trans
      (Anomaly.exact_su_colour_factor N Np).1)
  have fc:(Anomaly.freeC (Anomaly.adjointDim N):ℝ)=((N:ℝ)^2-1)/4:=by
    exact_mod_cast ((Anomaly.r_current_matches_free (Anomaly.adjointDim N)).2.symm.trans
      (Anomaly.exact_su_colour_factor N Np).2)
  rw [as₀,cs₀,fa,fc,(physical_one_loop n).1,(physical_one_loop n).2.1]
  push_cast
  refine ⟨by ring,by ring,by ring,by ring⟩

theorem cylinder_plus_KK_matches_free
    {gs α L G10 G5 r:ℝ}(hg:0<gs)(ha:0<α)(lp:0<L)(h10:0<G10)(g5p:0<G5)(rp:0<r)
    (N:ℕ)(Np:0<N)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G5)
    (n:ℕ):
    Tendsto (Letters.regulatedEnergy L ((Anomaly.adjointDim N:ℕ):ℝ)) (𝓝[>] 0)
      (𝓝 (Global.Casimir.absoluteEnergy L 0 G5+(subtracted energyPlus (3/16) n:ℝ)/L)):=by
  have color: (Anomaly.adjointDim N:ℝ)=(N:ℝ)^2-1:=by
    have h:(Anomaly.adjointDim N:ℝ)+1=(N:ℝ)^2:=by exact_mod_cast Anomaly.actual_adjoint_rank N Np
    linarith
  rw [color,(physical_one_loop n).2.2]
  push_cast
  convert (Global.Casimir.ordinary_Casimir_bridge hg ha lp h10 g5p rp N flux iib red).2 using 1
  ring

#print axioms classical_plus_KK_matches_free
#print axioms cylinder_plus_KK_matches_free
end AdS5CFT4.Moduli.KKWeyl
