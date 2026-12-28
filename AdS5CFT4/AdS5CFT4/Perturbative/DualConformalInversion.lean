import AdS5CFT4.Perturbative.DualMomentumPolygon
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
/-! # Actual dual inversion of every null polygon edge.
Bispinors are actual 2×2 complex matrices. Inversion on the non-null
patch preserves the closed rank-one edges and transforms the two
Weyl spinors by an explicit little-group convention. The determinant
weights of intervals follow before invoking any scattering formula. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual
open Matrix AdS5CFT4.SUSY
open scoped Matrix
theorem inverse_difference (A B:Mat) (HA:A.det≠0) (HB:B.det≠0):
    A⁻¹-B⁻¹= -(A⁻¹*(A-B)*B⁻¹):=by
  calc
    _=A⁻¹*(B*B⁻¹)-(A⁻¹*A)*B⁻¹:=by
      rw [Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr HB),
        Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr HA),mul_one,one_mul]
    _=_:=by noncomm_ring
theorem inverted_interval (A B:Mat) (HA:A.det≠0) (HB:B.det≠0):
    (A⁻¹-B⁻¹).det=(A-B).det/(A.det*B.det):=by
  rw [inverse_difference A B HA HB]
  simp only [Matrix.det_neg,Fintype.card_fin,Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  norm_num
  ring
def invU (A:Mat) (u:Weyl):Weyl:=A⁻¹ *ᵥ u
def invV (B:Mat) (v:Weyl):Weyl:= -(v ᵥ* B⁻¹)
theorem inverted_edge (A B:Mat) (u v:Weyl) (HA:A.det≠0) (HB:B.det≠0)
    (E:A-B=mom u v):A⁻¹-B⁻¹=mom (invU A u) (invV B v):=by
  rw [inverse_difference A B HA HB,E]
  unfold mom invU invV
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMulVec_neg]
def inversePolygon {n:ℕ} (p:Polygon n) (H:∀i≤n,(p.x i).det≠0):Polygon n where
  x:=fun i=>(p.x i)⁻¹
  u:=fun i=>invU (p.x i) (p.u i)
  v:=fun i=>invV (p.x (i+1)) (p.v i)
  closed:=by rw [p.closed]
  chiral_closed:=by rw [p.closed,p.chiral_closed]
  edge:=fun i I=>inverted_edge (p.x i) (p.x (i+1)) (p.u i) (p.v i)
    (H i I.le) (H (i+1) (by omega)) (p.edge i I)
theorem inverted_null {n:ℕ} (p:Polygon n) (H:∀i≤n,(p.x i).det≠0) (i:ℕ) (I:i<n):
    ((inversePolygon p H).x i-(inversePolygon p H).x (i+1)).det=0:=
  actual_edges_null (inversePolygon p H) i I
/-- In two complex dimensions adj(A)u=adj(B)u for A−B=u⊗v.
This is the exact matrix statement behind the neighboring chiral
spinor's nontrivial inversion weight. -/
theorem adjugate_rank_one (A B:Mat) (u v:Weyl) (E:A-B=mom u v):
    A.adjugate *ᵥ u=B.adjugate *ᵥ u:=by
  have F:A=B+mom u v:=by rw [←E];abel
  rw [F]
  ext i
  fin_cases i <;>
    simp [Matrix.adjugate_fin_two,Matrix.mulVec, dotProduct,Fin.sum_univ_two,mom,Matrix.vecMulVec] <;>ring
theorem spinor_scale (A B:Mat) (u v:Weyl) (HA:A.det≠0) (HB:B.det≠0)
    (E:A-B=mom u v):
    invU A u=(B.det/A.det)•invU B u:=by
  unfold invU
  rw [Matrix.inv_def A,Matrix.inv_def B,Ring.inverse_eq_inv,Ring.inverse_eq_inv,
    Matrix.smul_mulVec,Matrix.smul_mulVec,adjugate_rank_one A B u v E,smul_smul]
  have F:A.det⁻¹=(B.det/A.det)*B.det⁻¹:=by field_simp [HA,HB]
  rw [F]
end AdS5CFT4.Perturbative.Dual
#print axioms AdS5CFT4.Perturbative.Dual.inverted_interval
#print axioms AdS5CFT4.Perturbative.Dual.inverted_edge
#print axioms AdS5CFT4.Perturbative.Dual.spinor_scale
