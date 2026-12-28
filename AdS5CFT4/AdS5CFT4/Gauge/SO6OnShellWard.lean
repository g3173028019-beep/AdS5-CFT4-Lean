import AdS5CFT4.Gauge.SO6TraceTangent
/-! Symmetric physical SO(6) scalar variations and the on-constraint
adjoint current Ward identity for the parity-even matrix action. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators
theorem scalarRow_symmetric {S P DP:Mat}(hs:Sᵀ=S)(hp:Pᵀ=P)(hd:DPᵀ=DP):
    (scalarRow S P DP)ᵀ=scalarRow S P DP:=by
  unfold scalarRow
  simp only [Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_mul,hs,hp,hd]
  congr 1
  noncomm_ring

theorem gaugeScalarRow_symmetric {S F:Mat}(hs:Sᵀ=S)(hf:Fᵀ= -F):
    (gaugeScalarRow S F)ᵀ=gaugeScalarRow S F:=by
  unfold gaugeScalarRow
  simp only [Matrix.transpose_smul,Matrix.transpose_mul,hs,hf]
  congr 1
  noncomm_ring

theorem potentialRow_symmetric {T:Mat}(ht:Tᵀ=T)(g:ℝ):
    (potentialRow g T)ᵀ=potentialRow g T:=by
  simp [potentialRow,Matrix.transpose_smul,Matrix.transpose_sub,ht]

theorem scalarEuler_symmetric {T:Mat}(ht:Tᵀ=T)(g:ℝ)(P DP:Ix→Mat)(F:Ix→Ix→Mat)
    (hp:∀i,(P i)ᵀ=P i)(hd:∀i,(DP i)ᵀ=DP i)(hf:∀i j,(F i j)ᵀ= -F i j):
    (scalarEuler g T P DP F)ᵀ=scalarEuler g T P DP F:=by
  unfold scalarEuler
  simp only [Matrix.transpose_add,Matrix.transpose_sum,Matrix.transpose_smul,
    scalarRow_symmetric (inverse_symmetric ht) (hp _) (hd _),
    gaugeScalarRow_symmetric (inverse_symmetric ht) (hf _ _),potentialRow_symmetric ht]

theorem actual_constrained_current_conservation {T:Mat}(hn:T.det≠0)(ht:Tᵀ=T)(g:ℝ)
    (A:Ix→Mat)(dA:Ix→Ix→Mat)(P DP:Ix→Mat)
    (dQ:Ix→Ix→Ix→Mat)(ddQ:Ix→Ix→Ix→Ix→Mat)
    (dq:∀a i j,dQ a j i= -dQ a i j)
    (dd:∀a b i j,ddQ a b j i= -ddQ a b i j)
    (smooth:∀a b i j,ddQ a b i j=ddQ b a i j)
    (hp:∀i,(P i)ᵀ=P i)(hd:∀i,(DP i)ᵀ=DP i)
    (ha:∀i,(A i)ᵀ= -A i)(hda:∀i j,(dA i j)ᵀ= -dA i j)
    (station:∀H:Mat,Hᵀ=H→(T⁻¹*H).trace=0→
        (H*scalarEuler g T P DP (curvature g A dA)).trace=0):
    let Q:=fun i j=>displacement T (curvature g A dA i j)
    gaugeDivergence g T P DP (displacementCov2 g A dA Q dQ ddQ)=0:=by
  have hs:=scalarEuler_symmetric ht g P DP (curvature g A dA) hp hd (curvature_skew ha hda g)
  have E:=actual_constraint_comm hn ht hs station
  have W:=actual_noether_identity hn g A dA P DP dQ ddQ dq dd smooth
  rw [E,smul_zero,add_zero] at W
  exact W

#print axioms scalarEuler_symmetric
#print axioms actual_constrained_current_conservation
end AdS5CFT4.Gauge.SO6
