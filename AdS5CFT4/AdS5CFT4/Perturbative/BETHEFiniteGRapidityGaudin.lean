import AdS5CFT4.Perturbative.BETHEFiniteGRapidityJet

/-! Genuine local inverse from rapidity to physical momentum in the
finite-g two-root chart. The actual phase-count differential composed
with these inverse maps yields the rapidity Gaudin matrix used in the
asymptotic hexagon norm prescription. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter BES MagnonRep
open scoped Topology

def uPair(g p:ℝ):ℝ×ℝ:=(rapidity g p,rapidity g (-p))
def inversePair(g p:ℝ)(S:sin (p/2)≠0)(T:sin (-p/2)≠0)(z:ℝ×ℝ):ℝ×ℝ:=
  (pInverse g p S z.1,pInverse g (-p) T z.2)
def rapidityCounts(g p:ℝ)(L:ℕ)(S:sin (p/2)≠0)(T:sin (-p/2)≠0)(z:ℝ×ℝ):ℝ×ℝ:=
  twoCounts g L (inversePair g p S T z)

theorem inversePair_point(g p:ℝ)(S:sin (p/2)≠0)(T:sin (-p/2)≠0):
    inversePair g p S T (uPair g p)=(p,-p):=by
  unfold inversePair uPair
  rw [inverse_point,inverse_point]

def inverseD(g p:ℝ):(ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  ((uSlope g p)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
  ((uSlope g (-p))⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem inversePair_derivative(g p:ℝ)(S:sin (p/2)≠0)(T:sin (-p/2)≠0):
    HasFDerivAt (inversePair g p S T) (inverseD g p) (uPair g p):=by
  have A:HasDerivAt (pInverse g p S) (uSlope g p)⁻¹ ((uPair g p).1):=inverse_deriv g p S
  have B:HasDerivAt (pInverse g (-p) T) (uSlope g (-p))⁻¹ ((uPair g p).2):=inverse_deriv g (-p) T
  have F:=A.hasFDerivAt.comp (uPair g p)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=uPair g p))
  have G:=B.hasFDerivAt.comp (uPair g p)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=uPair g p))
  convert F.prodMk G using 1
  · rfl
  · ext z <;> simp [inverseD, mul_comm]

theorem actual_variable_change(g p:ℝ)(L:ℕ)(S:sin (p/2)≠0)(T:sin (-p/2)≠0)
    (D:DifferentiableAt ℝ (twoCounts g L) (p,-p)):
    (jacobianMatrix (fderiv ℝ (rapidityCounts g p L S T) (uPair g p))).det=
      (jacobianMatrix (fderiv ℝ (twoCounts g L) (p,-p))).det/(uSlope g p*uSlope g (-p)):=by
  let M:=fderiv ℝ (twoCounts g L) (p,-p)
  have A:HasFDerivAt (twoCounts g L) M (inversePair g p S T (uPair g p)):=by
    rw [inversePair_point]
    exact D.hasFDerivAt
  have B:HasFDerivAt (rapidityCounts g p L S T) (M.comp (inverseD g p)) (uPair g p):=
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

theorem positive_rapidity_gaudin {g G p:ℝ}(H:|g| ≤ G)
    (P:p∈pairChart G)(P0:0<p)(L:ℕ)(K:totalCap g<(L:ℝ))
    (S:sin (p/2)≠0)(T:sin (-p/2)≠0):
    (jacobianMatrix (fderiv ℝ (rapidityCounts g p L S T) (uPair g p))).det=
      (L:ℝ)*((L:ℝ)-deriv (scatteringAngle g) p)/(uSlope g p)^2 ∧
    0<(jacobianMatrix (fderiv ℝ (rapidityCounts g p L S T) (uPair g p))).det:=by
  obtain ⟨D,E,F⟩:=actual_positive_gaudin H P P0 L K
  rw [actual_variable_change g p L S T D,E,uSlope_even,pow_two]
  refine ⟨rfl,?_⟩
  exact div_pos (mul_pos (by have U:=totalCap_nonneg g;linarith)
    (positive_reduced_gaudin H P L K).2)
    (mul_pos (neg_pos.mpr (uSlope_negative g p S)) (neg_pos.mpr (uSlope_negative g p S)) |>.trans_eq (by ring))

#print axioms inversePair_derivative
#print axioms positive_rapidity_gaudin
end AdS5CFT4.Perturbative.BetheFiniteG
