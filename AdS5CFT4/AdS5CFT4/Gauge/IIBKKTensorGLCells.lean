import AdS5CFT4.Gauge.IIBLinearActualRicci
import AdS5CFT4.Gauge.IIBProductGeometry
/-! Product normal-coordinate jets for an external tensor perturbation
h_{μν}(x,y)=H_{μν}(x)Y(y) and all other metric components unperturbed.
Every external/internal/mixed cell of the original linearized Ricci
contraction is independent, preserving the curvature term from the
actual inverse variation. In particular the internal harmonic
Laplacian appears with exactly −1/2 in the external equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear.GL
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBProduct (I J M MM block block_mul block_inverse)

def blockSecond(E S:DDMat I):DDMat J
  | .inl a,.inl b=>block (E a b) 0
  | .inr a,.inr b=>block 0 (S a b)
  | _,_=>0

structure ModeJet where
  H:M
  D:DMat I
  F:DDMat I
  Y:ℝ
  DY:I→ℝ
  DDY:Mat I

def metricPerturb(P:ModeJet):MM:=block (P.Y•P.H) 0
def secondPerturb(P:ModeJet):DDMat J
  | .inl a,.inl b=>block (P.Y•P.F a b) 0
  | .inl a,.inr b=>block (P.DY b•P.D a) 0
  | .inr a,.inl b=>block (P.DY a•P.D b) 0
  | .inr a,.inr b=>block (P.DDY a b•P.H) 0

theorem block_neg(A B:M):-(block A B)=block (-A) (-B):=by ext i j;cases i <;>cases j <;>simp [block]
theorem block_invVariation {g s:M}(hg:g.det≠0)(hs:s.det≠0)(P:ModeJet):
    invVariation (block g s) (metricPerturb P)=block (P.Y•invVariation g P.H) 0:=by
  unfold invVariation metricPerturb
  rw [block_inverse hg hs,block_neg,block_mul,block_mul]
  simp [Matrix.mul_smul,Matrix.smul_mul]

def linearCell {n:Type*}[Fintype n][DecidableEq n](G H:Mat n)(E F:DDMat n)(i j k l:n):ℝ:=
  invVariation G H k l*(low (E k) l i j-low (E j) l i k)+
    G⁻¹ k l*(low (F k) l i j-low (F j) l i k)

theorem linearRicci_cells {n:Type*}[Fintype n][DecidableEq n]
    (G H:Mat n)(E F:DDMat n)(i j:n):
    linearRicci G H E F i j=∑k:n,∑l:n,linearCell G H E F i j k l:=by
  unfold linearRicci linearGammaPart linearCell
  apply Finset.sum_congr rfl;intro k _
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro l _
  ring

def cell(g s:M)(E S:DDMat I)(P:ModeJet)(i j k l:J):ℝ:=
  linearCell (block g s) (metricPerturb P) (blockSecond E S) (secondPerturb P) i j k l

theorem mixed_contract0 {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)
    (i j:J)(k l:I):
    cell g s E S P i j (.inl k) (.inr l)=0 ∧
    cell g s E S P i j (.inr k) (.inl l)=0:=by
  constructor <;>simp [cell,linearCell,block_invVariation hg hs,block_inverse hg hs,block]

theorem ext_ext_cell {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)(i j k l:I):
    cell g s E S P (.inl i) (.inl j) (.inl k) (.inl l)=
      P.Y*linearCell g P.H E P.F i j k l:=by
  unfold cell linearCell
  rw [block_invVariation hg hs,block_inverse hg hs]
  simp [block,blockSecond,secondPerturb,low,Matrix.smul_apply,smul_eq_mul]
  ring

theorem ext_int_cell {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)(i j k l:I):
    cell g s E S P (.inl i) (.inl j) (.inr k) (.inr l)=
      -(s⁻¹ k l*P.DDY k l*P.H i j)/2:=by
  unfold cell linearCell
  rw [block_invVariation hg hs,block_inverse hg hs]
  simp [block,blockSecond,secondPerturb,low,Matrix.smul_apply,smul_eq_mul]
  ring

theorem int_ext_cell {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)(i j k l:I):
    cell g s E S P (.inr i) (.inr j) (.inl k) (.inl l)=
      -(g⁻¹ k l*P.DDY j i*P.H l k)/2:=by
  unfold cell linearCell
  rw [block_invVariation hg hs,block_inverse hg hs]
  simp [block,blockSecond,secondPerturb,low,Matrix.smul_apply,smul_eq_mul]
  ring

theorem int_int_cell {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)(i j k l:I):
    cell g s E S P (.inr i) (.inr j) (.inr k) (.inr l)=0:=by
  unfold cell linearCell
  rw [block_invVariation hg hs,block_inverse hg hs]
  simp [block,blockSecond,secondPerturb,low]

theorem left_mixed_ext_cell {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)(i j k l:I):
    cell g s E S P (.inl i) (.inr j) (.inl k) (.inl l)=
      g⁻¹ k l*P.DY j*(P.D l i k-P.D i l k)/2:=by
  unfold cell linearCell
  rw [block_invVariation hg hs,block_inverse hg hs]
  simp [block,blockSecond,secondPerturb,low,Matrix.smul_apply,smul_eq_mul]
  ring

theorem right_mixed_ext_cell {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)(i j k l:I):
    cell g s E S P (.inr i) (.inl j) (.inl k) (.inl l)=
      g⁻¹ k l*P.DY i*(P.D k l j-P.D j l k)/2:=by
  unfold cell linearCell
  rw [block_invVariation hg hs,block_inverse hg hs]
  simp [block,blockSecond,secondPerturb,low,Matrix.smul_apply,smul_eq_mul]
  ring

theorem left_mixed_int_cell {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)(i j k l:I):
    cell g s E S P (.inl i) (.inr j) (.inr k) (.inr l)=0:=by
  unfold cell linearCell
  rw [block_invVariation hg hs,block_inverse hg hs]
  simp [block,blockSecond,secondPerturb,low]

theorem right_mixed_int_cell {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)(i j k l:I):
    cell g s E S P (.inr i) (.inl j) (.inr k) (.inr l)=0:=by
  unfold cell linearCell
  rw [block_invVariation hg hs,block_inverse hg hs]
  simp [block,blockSecond,secondPerturb,low]

#print axioms ext_ext_cell
#print axioms ext_int_cell
#print axioms int_ext_cell
#print axioms left_mixed_ext_cell
#print axioms right_mixed_ext_cell
end AdS5CFT4.Gauge.IIBLinear.GL
