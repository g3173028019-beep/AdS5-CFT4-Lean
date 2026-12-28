import AdS5CFT4.Moduli.CoulombThresholdPolarRead
import AdS5CFT4.Moduli.CoulombThresholdFiniteProbes
/-! The actual finite-color probe family, not an assumed quadratic
position measurement. The cusp removes every different mass and
every massless constant; at the given isolated threshold, the
square-rooted 21 measured weights fix the direction. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open Real Filter Set Finset MultiPhoton StaticForce
open scoped Topology BigOperators
theorem actual_isolated_21_direction{N M:ℕ}(g h:ℝ)(x:Positions N)(y:Positions M)
 (sx:∀r:RootPair N,rootD x r≠0)(sy:∀r:RootPair M,rootD y r≠0)
 (B:RootPair N→FullScalarFrame)(C:RootPair M→FullScalarFrame)
 (hB:framesAdapted x B)(hC:framesAdapted y C)
 (r:RootPair N)(q:RootPair M){S:ℝ}(HS:0<S)
 (R:4*(rootMass g x r)^2=S)(Q:4*(rootMass h y q)^2=S)
 (UX:∀p:RootPair N,4*(rootMass g x p)^2=S→p=r)
 (UY:∀p:RootPair M,4*(rootMass h y p)^2=S→p=q)
 (c d:RealSix→ℝ)
 (diag:∀i:Fin 6,∀s>0,polarizedSpectrum g x B (basisProbe i) (c (basisProbe i)) s=
    polarizedSpectrum h y C (basisProbe i) (d (basisProbe i)) s)
 (pair:∀i j:Fin 6,i<j→∀s>0,polarizedSpectrum g x B (probePair i j) (c (probePair i j)) s=
    polarizedSpectrum h y C (probePair i j) (d (probePair i j)) s):
 ∃a:ℝ,a≠0 ∧ ∀I:Fin 6,rootD x r I=a*rootD y q I:=by
 have E(u:RealSix)(F:∀s>0,polarizedSpectrum g x B u (c u) s=polarizedSpectrum h y C u (d u) s):
    transverseWeight (rootD x r) u=transverseWeight (rootD y q) u:=by
  have P:∀s>0,weightedSpectrum (rootMass g x) (fun p=>transverseWeight (rootD x p) u) (c u) s=
   weightedSpectrum (rootMass h y) (fun p=>transverseWeight (rootD y p) u) (d u) s:=by
    intro s S0
    simpa only [actual_polarized_spectrum g x sx B hB,actual_polarized_spectrum h y sy C hC] using F s S0
  have W:=unique_weighted_at _ _ _ _ (c u) (d u) P HS
  rw [isolated_root_weight _ _ r R UX,isolated_root_weight _ _ q Q UY] at W
  exact W
 exact recover_line_21 (sx r) (sy q) (fun i=>E _ (diag i)) (fun i j ij=>E _ (pair i j ij))
#print axioms actual_isolated_21_direction
end AdS5CFT4.Moduli.CoulombThreshold
