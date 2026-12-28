import AdS5CFT4.Perturbative.FermionFiniteGGaudin

/-! The actual change to rapidity variables for the sector-correct
SU(1|1) graded scattering count, in the physical chart of the previous leaf.
The source norm formula is still a physical asymptotic prescription. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter BES MagnonRep
open scoped Topology

def rapidityCountsF(g p:ℝ)(L:ℕ)(S:sin (p/2)≠0)(T:sin (-p/2)≠0)(z:ℝ×ℝ):ℝ×ℝ:=
  countsF g L (inversePair g p S T z)

theorem fermion_variable_change(g p:ℝ)(L:ℕ)(S:sin (p/2)≠0)(T:sin (-p/2)≠0)
    (D:DifferentiableAt ℝ (countsF g L) (p,-p)):
    (jacobianMatrix (fderiv ℝ (rapidityCountsF g p L S T) (uPair g p))).det=
      (jacobianMatrix (fderiv ℝ (countsF g L) (p,-p))).det/(uSlope g p*uSlope g (-p)):=by
  let M:=fderiv ℝ (countsF g L) (p,-p)
  have A:HasFDerivAt (countsF g L) M (inversePair g p S T (uPair g p)):=by
    rw [inversePair_point]
    exact D.hasFDerivAt
  have B:HasFDerivAt (rapidityCountsF g p L S T) (M.comp (inverseD g p)) (uPair g p):=
    A.comp (uPair g p) (inversePair_derivative g p S T)
  rw [B.fderiv]
  have F:inverseD g p (1,0)=(uSlope g p)⁻¹ • ((1,0):ℝ×ℝ):=by simp [inverseD]
  have G:inverseD g p (0,1)=(uSlope g (-p))⁻¹ • ((0,1):ℝ×ℝ):=by simp [inverseD]
  unfold jacobianMatrix
  rw [Matrix.det_fin_two,Matrix.det_fin_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,ContinuousLinearMap.comp_apply,F,G,map_smul,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  change (uSlope g p)⁻¹*(M (1,0)).1*((uSlope g (-p))⁻¹*(M (0,1)).2)-
    (uSlope g (-p))⁻¹*(M (0,1)).1*((uSlope g p)⁻¹*(M (1,0)).2)=_
  have X:uSlope g p≠0:=(uSlope_negative g p S).ne
  have Y:uSlope g (-p)≠0:=(uSlope_negative g (-p) T).ne
  change _=((M (1,0)).1*(M (0,1)).2-(M (0,1)).1*(M (1,0)).2)/(uSlope g p*uSlope g (-p))
  field_simp [X,Y] <;>ring

theorem fermion_rapidity_gaudin {g G p:ℝ}(H:|g| ≤ G)
    (P:p∈pairChart G)(P0:0<p)(L:ℕ)(K:fermionCap g<(L:ℝ))
    (S:sin (p/2)≠0)(T:sin (-p/2)≠0):
    (jacobianMatrix (fderiv ℝ (rapidityCountsF g p L S T) (uPair g p))).det=
      (L:ℝ)*((L:ℝ)+deriv (fermionPairAngle g) p)/(uSlope g p)^2 ∧
    0<(jacobianMatrix (fderiv ℝ (rapidityCountsF g p L S T) (uPair g p))).det:=by
  obtain ⟨D,E,F⟩:=actual_fermion_Gaudin H P P0 L K
  rw [fermion_variable_change g p L S T D,E,uSlope_even,pow_two]
  refine ⟨rfl,?_⟩
  exact div_pos (mul_pos (by have U:=fermionCap_nonneg g;linarith)
    (fermion_positive_reduced H P L K))
    (mul_pos (neg_pos.mpr (uSlope_negative g p S)) (neg_pos.mpr (uSlope_negative g p S)) |>.trans_eq (by ring))

#print axioms fermion_rapidity_gaudin
end AdS5CFT4.Perturbative.BetheFiniteG
