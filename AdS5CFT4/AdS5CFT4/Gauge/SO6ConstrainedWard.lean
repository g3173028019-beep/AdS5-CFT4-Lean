import AdS5CFT4.Gauge.SO6TraceTangent
/-! On-constraint covariant vector divergence. The local scalar
Euler row is assumed symmetric as appropriate on the physical
symmetric T slice; the preceding trace tangent theorem, not an
assumption of vanishing unconstrained scalar matrix row, supplies
the commutator cancellation. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix

theorem actual_constrained_current_conservation {T:Mat}(hn:T.det≠0)(ht:Tᵀ=T)(g:ℝ)
    (A:Ix→Mat)(dA:Ix→Ix→Mat)(P DP:Ix→Mat)
    (dQ:Ix→Ix→Ix→Mat)(ddQ:Ix→Ix→Ix→Ix→Mat)
    (dq:∀a i j,dQ a j i= -dQ a i j)
    (dd:∀a b i j,ddQ a b j i= -ddQ a b i j)
    (smooth:∀a b i j,ddQ a b i j=ddQ b a i j)
    (hs:(scalarEuler g T P DP (curvature g A dA))ᵀ=scalarEuler g T P DP (curvature g A dA))
    (station:∀H:Mat,Hᵀ=H→(T⁻¹*H).trace=0→
        (H*scalarEuler g T P DP (curvature g A dA)).trace=0):
    let Q:=fun i j=>displacement T (curvature g A dA i j)
    gaugeDivergence g T P DP (displacementCov2 g A dA Q dQ ddQ)=0:=by
  have E:=actual_constraint_comm hn ht hs station
  have W:=actual_noether_identity hn g A dA P DP dQ ddQ dq dd smooth
  dsimp only at W
  rw [E,smul_zero,add_zero] at W
  exact W

#print axioms actual_constrained_current_conservation
end AdS5CFT4.Gauge.SO6
