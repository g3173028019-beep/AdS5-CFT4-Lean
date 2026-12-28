import AdS5CFT4.Perturbative.GKPCharges
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A true global, periodic conformal string coordinate

Prove the positive σ(θ) map is onto by its exact winding-one shift and the
intermediate value theorem. Its order-isomorphic inverse is differentiable
at every point, including the folds. Weighted derivatives already computed
are therefore ordinary conformal worldsheet derivatives, not just formal
changes of the integration variable.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP
open Real Set Filter
open scoped Topology

theorem sigma_onto {q : ℝ} (Q : 0<q) : Function.Surjective (sigma q) := by
  have p : Function.Periodic (fun θ=>sigma q θ-θ) (2*π) :=fun θ=>by dsimp only;rw [chart_period Q];ring
  have m (i : ℤ) : sigma q ((i:ℝ)*(2*π))=(i:ℝ)*(2*π) := by
    have e:=(p.zsmul i) 0
    simpa [sigma,sub_eq_zero,zsmul_eq_mul] using e
  have c : Continuous (sigma q) := continuous_iff_continuousAt.mpr (fun x=>(sigma_deriv Q x).continuousAt)
  intro s
  obtain ⟨n,h⟩:=exists_nat_gt |s|
  let A:ℝ:=(n:ℝ)*(2*π)
  have b : |s|≤A:=by
    dsimp [A];nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0≤2*π-1 by linarith [Real.pi_gt_three]),h.le]
  have L:=m (-(n:ℤ));have H:=m (n:ℤ)
  change sigma q A=A at H
  have l : sigma q (-A)= -A :=by simpa [A] using L
  have left : -A≤A :=by linarith [abs_nonneg s]
  have t : s∈Icc (sigma q (-A)) (sigma q A):=by
    rw [l,H];exact abs_le.mp b
  obtain ⟨θ,_,e⟩:=(intermediate_value_Icc left c.continuousOn) t
  exact ⟨θ,e⟩

def chart {q : ℝ} (Q : 0<q) : ℝ ≃o ℝ := (sigma_monotone Q).orderIsoOfSurjective (sigma q) (sigma_onto Q)
def angle {q : ℝ} (Q : 0<q) (s : ℝ) := (chart Q).symm s
theorem inverse_of {q : ℝ} (Q : 0<q) (s : ℝ) : sigma q (angle Q s)=s :=
  (sigma_monotone Q).orderIsoOfSurjective_self_symm_apply (sigma q) (sigma_onto Q) s
theorem angle_step {q : ℝ} (Q : 0<q) (s : ℝ) : angle Q (s+2*π)=angle Q s+2*π :=by
  apply (sigma_monotone Q).injective;rw [inverse_of,chart_period Q,inverse_of]
theorem angle_deriv {q : ℝ} (Q : 0<q) (s : ℝ) :
    HasDerivAt (angle Q) (jac q (kappa q) (angle Q s))⁻¹ s := by
  apply HasDerivAt.of_local_left_inverse (f:=sigma q) (g:=angle Q) (chart Q).symm.continuous.continuousAt
    (sigma_deriv Q _) (jac_pos Q (kappa_pos Q) _).ne'
  exact Eventually.of_forall (inverse_of Q)

theorem physical_spatial_derivative {q : ℝ} (Q : 0<q) (s : ℝ) {F : ℝ→ℝ} {v : ℝ}
    (jet : IsDs q (kappa q) F v (angle Q s)) :
    HasDerivAt (fun t=>F (angle Q t)) v s := by
  unfold IsDs at jet
  simpa [Function.comp_def,mul_assoc,(jac_pos Q (kappa_pos Q) (angle Q s)).ne'] using jet.comp s (angle_deriv Q s)

theorem closed_embedding {q : ℝ} (Q : 0<q) (t s : ℝ) :
    X q (kappa q) (omega q) t (angle Q (s+2*π))=X q (kappa q) (omega q) t (angle Q s) := by
  rw [angle_step]
  simp [X,r,c,Real.sin_add_two_pi]

end AdS5CFT4.Perturbative.GKP
#print axioms AdS5CFT4.Perturbative.GKP.physical_spatial_derivative
#print axioms AdS5CFT4.Perturbative.GKP.closed_embedding
