import AdS5CFT4.Moduli.CoulombBlockDerivative
/-! Exact interacting parity of the off-block W fields in the
original reduced SYM action, for arbitrary two noncommuting light
blocks, all gauge and scalar labels, and arbitrary spacetime chart.
A single W-block pair has no linear or odd cubic self-source even
in noncommuting light fields; quadratic light-W couplings remain.
-/
namespace AdS5CFT4.Moduli.CoulombBlock
open Gauge Matrix Finset
open scoped BigOperators
variable {R:Type*}[CommRing R]{N M:ℕ}

theorem trace_lift(e:Fin N⊕Fin M≃Fin (N+M))(X:Joined N M R):(lift e X).trace=X.trace:=by
  change ∑i:Fin (N+M),X (e.symm i) (e.symm i)=∑i:Fin N⊕Fin M,X i i
  exact e.symm.sum_comp (fun i=>X i i)
theorem trace_od(e:Fin N⊕Fin M≃Fin (N+M))(Z:Rect N M R)(W:Rect M N R):(od e Z W).trace=0:=by
  rw [od,trace_lift,Matrix.trace_fromBlocks]
  simp

theorem pair_diag_off(e:Fin N⊕Fin M≃Fin (N+M))(A:Colour N R)(B:Colour M R)(Z:Rect N M R)(W:Rect M N R):
    pair (bd e A B) (od e Z W)=0:=by rw [pair,bd_od,trace_od]

theorem linear_tensor_off(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(A:Bosons N R)(B:Bosons M R)
    (Z:Label→Rect N M R)(W:Label→Rect M N R)(i j:Label):
    tangentTensor p (light e A B) (heavy e Z W) i j=
      od e (rectCoupled p A B i (Z j)-rectCoupled p A B j (Z i))
        (rectCoupled p B A i (W j)-rectCoupled p B A j (W i)):=by
  unfold tangentTensor heavy
  rw [literal_bifundamental,literal_bifundamental,rects_sub]
theorem heavy_commutator_diag(e:Fin N⊕Fin M≃Fin (N+M))(Z:Label→Rect N M R)(W:Label→Rect M N R)(i j:Label):
    bracket (heavy e Z W i) (heavy e Z W j)=
      bd e (Z i*W j-Z j*W i) (W i*Z j-W j*Z i):=by
  unfold bracket heavy
  rw [od_od,od_od,blocks_sub]

theorem actual_zero_odd_coeff(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(A:Bosons N R)(B:Bosons M R)
    (Z:Label→Rect N M R)(W:Label→Rect M N R)(i j:Label):
    pair (tensor p (light e A B) i j) (tangentTensor p (light e A B) (heavy e Z W) i j)=0 ∧
    pair (tangentTensor p (light e A B) (heavy e Z W) i j)
      (bracket (heavy e Z W i) (heavy e Z W j))=0:=by
  rw [literal_block_field,linear_tensor_off,heavy_commutator_diag]
  exact ⟨pair_diag_off e _ _ _ _,(pair_symm _ _).trans (pair_diag_off e _ _ _ _)⟩

theorem exact_action_even(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(A:Bosons N R)(B:Bosons M R)
    (Z:Label→Rect N M R)(W:Label→Rect M N R)(k t:R)(ht:∀μ,p.partialD μ t=0)(weights:Label→R):
    density p k weights (Gauge.shift (light e A B) (heavy e Z W) t)=
      density p k weights (Gauge.shift (light e A B) (heavy e Z W) (-t)):=by
  have hn:∀μ,p.partialD μ (-t)=0:=by simp [ht]
  rw [density_shift p k weights _ _ t ht,density_shift p k weights _ _ (-t) hn]
  have f:firstDensity p k weights (light e A B) (heavy e Z W)=0:=by
    unfold firstDensity
    simp_rw [fun i j=>(actual_zero_odd_coeff p e A B Z W i j).1]
    simp
  rw [f]
  simp only [pair_add_left,pair_add_right,pair_smul_left,pair_smul_right]
  simp_rw [fun i j=>pair_symm (bracket (heavy e Z W i) (heavy e Z W j))
    (tangentTensor p (light e A B) (heavy e Z W) i j),fun i j=>(actual_zero_odd_coeff p e A B Z W i j).2]
  simp
#print axioms actual_zero_odd_coeff
#print axioms exact_action_even
end AdS5CFT4.Moduli.CoulombBlock
