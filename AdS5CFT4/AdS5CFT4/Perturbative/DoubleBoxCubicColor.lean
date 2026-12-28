import AdS5CFT4.Perturbative.ThermalHardColor
import AdS5CFT4.Perturbative.BCJFourCurrent
/-! Actual six cubic vertices and seven internal SU(N) adjoint color
indices for a two-loop four-point planar double box, crossed double
box, and its triangle-sharing Jacobi partner. The trivalent graph
identity follows from the original normalized traceless generator
resolution; no graph-level color factor is postulated. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleBoxColor
open Matrix Finset AdS5CFT4.Perturbative.AdjointBox
open AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.ThermalHard

variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

theorem pair_distinct (h:0<N) (B:TraceBasis N ι) (X Y:M N) (H:X.trace=0) :
    ∑ a:ι,(B.T a*X).trace*(B.T a*Y).trace=(X*Y).trace/2 := by
  have J:project X=X:=by simp [project,H]
  have E:(X*Y).trace=∑a:ι,(2*(B.T a*X).trace)*(B.T a*Y).trace:=by
    calc
      _=(project X*Y).trace:=by rw [J]
      _=_:=by
        rw [basis_resolution h B,Matrix.sum_mul,Matrix.trace_sum]
        simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  rw [show (∑a:ι,(2*(B.T a*X).trace)*(B.T a*Y).trace)=
      2*(∑a:ι,(B.T a*X).trace*(B.T a*Y).trace) by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro a _;ring] at E
  linear_combination -E/2

theorem actual_internal_edge (h:0<N) (B:TraceBasis N ι) (a b c d:ι) :
    ∑ e:ι,structConst B e a b*structConst B e c d=
      -2*((BCJFour.comm (B.T a) (B.T b))*(BCJFour.comm (B.T c) (B.T d))).trace := by
  unfold structConst
  have E (e:ι): (-(2*Complex.I)*(B.T e*bracket (B.T a) (B.T b)).trace)*
      (-(2*Complex.I)*(B.T e*bracket (B.T c) (B.T d)).trace)=
      (-4:ℂ)*((B.T e*bracket (B.T a) (B.T b)).trace*
        (B.T e*bracket (B.T c) (B.T d)).trace):=by
    linear_combination 4*(B.T e*bracket (B.T a) (B.T b)).trace*
      (B.T e*bracket (B.T c) (B.T d)).trace*Complex.I_sq
  simp_rw [E]
  rw [←Finset.mul_sum,pair_distinct h B _ _ (trace_bracket _ _)]
  change -4*(((BCJFour.comm (B.T a) (B.T b))*(BCJFour.comm (B.T c) (B.T d))).trace/2)=_
  ring

def edgeP (B:TraceBasis N ι) (a x y z:ι) : ℂ :=
  ∑ e:ι,structConst B e a x*structConst B e y z
def edgeNP (B:TraceBasis N ι) (a x y z:ι) : ℂ :=
  ∑ e:ι,structConst B e a y*structConst B e x z
def edgeTriangle (B:TraceBasis N ι) (a x y z:ι) : ℂ :=
  ∑ e:ι,structConst B e x y*structConst B e a z

theorem actual_edge_reconnect (h:0<N) (B:TraceBasis N ι) (a x y z:ι) :
    edgeP B a x y z-edgeNP B a x y z+edgeTriangle B a x y z=0 := by
  unfold edgeP edgeNP edgeTriangle
  rw [actual_internal_edge h,actual_internal_edge h,actual_internal_edge h]
  have C:=BCJFour.color_Jacobi (B.T a) (B.T x) (B.T y) (B.T z)
  unfold BCJFour.color at C
  have S:BCJFour.comm (B.T y) (B.T a)= -BCJFour.comm (B.T a) (B.T y) := by
    unfold BCJFour.comm;abel
  rw [S,neg_mul,Matrix.trace_neg] at C
  linear_combination -2*C

/-- Labels x=left vertical, u=left lower horizontal,
y=central vertical, v=right lower horizontal, w=right vertical,
z=right upper horizontal. The seventh edge e joins the two remaining
cubic vertices. The six-letter tuple records EACH internal color
that survives the indicated local reconnection. -/
abbrev RestIndex (ι:Type*) := Fin 6→ι
def rest (B:TraceBasis N ι) (b c d:ι) (q:RestIndex ι) : ℂ :=
  structConst B b (q 0) (q 3)*
  structConst B (q 3) (q 1) (q 4)*
  structConst B c (q 4) (q 5)*
  structConst B d (q 5) (q 2)

def planar (B:TraceBasis N ι) (a b c d:ι) : ℂ :=
  ∑ q:RestIndex ι,∑ e:ι,
     structConst B e a (q 0)*structConst B e (q 1) (q 2)*rest B b c d q
def crossed (B:TraceBasis N ι) (a b c d:ι) : ℂ :=
  ∑ q:RestIndex ι,∑ e:ι,
     structConst B e a (q 1)*structConst B e (q 0) (q 2)*rest B b c d q
def triangle (B:TraceBasis N ι) (a b c d:ι) : ℂ :=
  ∑ q:RestIndex ι,∑ e:ι,
     structConst B e (q 0) (q 1)*structConst B e a (q 2)*rest B b c d q

theorem actual_six_vertex_Jacobi (h:0<N) (B:TraceBasis N ι) (a b c d:ι) :
    planar B a b c d-crossed B a b c d+triangle B a b c d=0 := by
  unfold planar crossed triangle
  simp_rw [←Finset.sum_mul,←Finset.sum_sub_distrib,←Finset.sum_add_distrib,
    ←sub_mul,←add_mul]
  change (∑ q:RestIndex ι,(edgeP B a (q 0) (q 1) (q 2)-
    edgeNP B a (q 0) (q 1) (q 2)+edgeTriangle B a (q 0) (q 1) (q 2))*
      rest B b c d q)=0
  simp [actual_edge_reconnect h B]

end AdS5CFT4.Perturbative.DoubleBoxColor
#print axioms AdS5CFT4.Perturbative.DoubleBoxColor.actual_internal_edge
#print axioms AdS5CFT4.Perturbative.DoubleBoxColor.actual_six_vertex_Jacobi
