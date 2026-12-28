import AdS5CFT4.SUSY.MHVComponent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! # Actual planar dual momentum null polygon.
Take the existing independent Weyl spinors and exact total momentum Ward
constraint, not a separately chosen polygon. Cumulative bispinors close
exactly, and the actual null edges are rank-one matrix differences.
Complex all-outgoing kinematics deliberately avoid assuming real positive
energies sum to zero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual
open Matrix Finset AdS5CFT4.SUSY
open scoped Matrix
abbrev Mat:=Matrix (Fin 2) (Fin 2) ℂ
def mom (u v:Weyl):Mat:=Matrix.vecMulVec u v
theorem mom_read (u v:Weyl) (a b:Fin 2):mom u v a b=AdS5CFT4.SUSY.momentum u v a b:=rfl
theorem null_mom (u v:Weyl):(mom u v).det=0:=Matrix.det_vecMulVec u v
def extend {n:ℕ} (N:0<n) (u:Fin n→Weyl) (i:ℕ):Weyl:=
    if H:i<n then u ⟨i,H⟩ else u ⟨0,N⟩
theorem extend_read {n:ℕ} (N:0<n) (u:Fin n→Weyl) (i:Fin n):extend N u i=u i:=by
  simp [extend,i.isLt]
theorem extend_close {n:ℕ} (N:0<n) (u:Fin n→Weyl):extend N u n=extend N u 0:=by
  simp [extend,N]
def vertices (base:Mat) (u v:ℕ→Weyl) (i:ℕ):Mat:=
    base-∑ a∈range i,mom (u a) (v a)
theorem vertex_zero (base:Mat) (u v:ℕ→Weyl):vertices base u v 0=base:=by simp [vertices]
theorem vertex_step (base:Mat) (u v:ℕ→Weyl) (i:ℕ):
    vertices base u v i-vertices base u v (i+1)=mom (u i) (v i):=by
  unfold vertices
  rw [sum_range_succ]
  abel
theorem actual_total {n:ℕ} (N:0<n) (u v:Fin n→Weyl):
    ((∑ i∈range n,mom (extend N u i) (extend N v i)):Mat) =
      fun a b=>Ward.totalP u v a b:=by
  rw [←Fin.sum_univ_eq_sum_range (fun i=>mom (extend N u i) (extend N v i)) n]
  ext a b
  simp only [Matrix.sum_apply,extend_read,mom_read,Ward.totalP]
/-- No extra momentum or spacing assumption; the color ordering is
represented by the finite leg list. Only the chiral endpoint needs to
be periodic for the Parke–Taylor cyclic factor below. -/
structure Polygon (n:ℕ) where
  x:ℕ→Mat
  u:ℕ→Weyl
  v:ℕ→Weyl
  closed:x n=x 0
  chiral_closed:u n=u 0
  edge:∀i<n,x i-x (i+1)=mom (u i) (v i)
def fromWard {n:ℕ} (N:0<n) (u v:Fin n→Weyl) (base:Mat)
    (H:∀a b,Ward.totalP u v a b=0):Polygon n where
  x:=vertices base (extend N u) (extend N v)
  u:=extend N u
  v:=extend N v
  closed:=by
    rw [vertex_zero,vertices,actual_total]
    have E:(fun a b=>Ward.totalP u v a b)=(0:Mat):=by ext a b;exact H a b
    rw [E,sub_zero]
  chiral_closed:=extend_close N u
  edge:=fun i _=>vertex_step base (extend N u) (extend N v) i
theorem actual_edges_null {n:ℕ} (p:Polygon n) (i:ℕ) (I:i<n):
    (p.x i-p.x (i+1)).det=0:=by rw [p.edge i I,null_mom]
theorem sum_edges {n:ℕ} (p:Polygon n):(∑ i∈range n,mom (p.u i) (p.v i))=0:=by
  have E:(∑ i∈range n,mom (p.u i) (p.v i))=∑ i∈range n,(p.x i-p.x (i+1)):=by
    apply sum_congr rfl;intro i I;exact (p.edge i (mem_range.mp I)).symm
  rw [E,sum_range_sub',p.closed,sub_self]
/-- Closure and the original single Ward momentum constraint are
equivalent for the actual cumulative construction. -/
theorem ward_close_iff {n:ℕ} (N:0<n) (u v:Fin n→Weyl) (base:Mat):
    vertices base (extend N u) (extend N v) n=base↔∀a b,Ward.totalP u v a b=0:=by
  rw [vertices,actual_total]
  constructor
  · intro H a b
    have E:=congrArg (fun M:Mat=>M a b) H
    change base a b-Ward.totalP u v a b=base a b at E
    exact sub_eq_self.mp E
  · intro H
    have E:(fun a b=>Ward.totalP u v a b)=(0:Mat):=by ext a b;exact H a b
    rw [E,sub_zero]
end AdS5CFT4.Perturbative.Dual
#print axioms AdS5CFT4.Perturbative.Dual.ward_close_iff
#print axioms AdS5CFT4.Perturbative.Dual.actual_edges_null
