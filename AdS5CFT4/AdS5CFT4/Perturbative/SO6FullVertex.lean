import AdS5CFT4.Perturbative.SO6GaugeFlavour
/-! # Reconstructed planar SO(6) one-loop graph operator
The physical diagram-content input is a quartic scalar face + a
flavor-preserving gluon exchange + SO(6)-covariant external self-energies
on the two lines. No numbers are assigned to those last diagrams. Their
sum is fixed by the short gauge-invariant highest weight trace. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6
open Matrix AdS5CFT4.SUSY.Polarized AdS5CFT4.Protected.KK.S5
open scoped BigOperators
structure Residual where
  exchange:ℂ
  left:ℂ
  right:ℂ
  selfE:State
  covariant:flavourWard selfE
def residualCoefficient (P:Residual):=P.exchange+(P.left+P.right)*P.selfE 0 0
def graphs (P:Residual) (T:State):=potential T+blindKernel P.exchange P.left P.right P.selfE T
def cyclicGraphs (P:Residual) (T:State):=graphs P T+(graphs P T.transpose).transpose

theorem scalar_residual (P:Residual) (T:State):graphs P T=completed (residualCoefficient P) T:=by
  rw [graphs,planar_remainder _ _ _ _ P.covariant];rfl
theorem cyclic_residual (P:Residual) (T:State):cyclicGraphs P T=circleRow (residualCoefficient P) T:=by
  simp only [cyclicGraphs,circleRow,swapped,scalar_residual]

variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def physical_ward (P:Residual) (ι:Type*) [Fintype ι] [DecidableEq ι]:Prop:=
  ∀Y:F→Mat ι ℂ,(∀s,(Y s).IsHermitian ∧ (Y s).trace=0)→ observable (cyclicGraphs P (pure polar polar)) Y=0

theorem effective_link {a b:ι} (A:a≠b) (P:Residual) (W:physical_ward P ι) (T:State):
    graphs P T=(2:ℂ) • T+T.trace • (1:State)-(2:ℂ) • T.transpose:=by
  have Z:actualWard (residualCoefficient P) ι:=by intro Y h;rw [←cyclic_residual];exact W Y h
  rw [scalar_residual,all_links A Z];rfl
theorem holomorphic_spin_chain {a b:ι} (A:a≠b) (P:Residual) (W:physical_ward P ι) {u v:Source}
    (iso:dot6 u v=0):graphs P (pure u v)=(2:ℂ) • (pure u v-pure v u):=by
  rw [effective_link A P W];exact closed_holomorphic iso
theorem konishi_graphs (g:ℝ) {a b:ι} (A:a≠b) (P:Residual) (W:physical_ward P ι) (Y:F→Mat ι ℂ):
    ((g*Fintype.card ι/(16*Real.pi^2):ℝ):ℂ)*observable (cyclicGraphs P 1) Y=
    ((3*(g*Fintype.card ι)/(4*Real.pi^2):ℝ):ℂ)*observable 1 Y:=by
  rw [cyclic_residual];apply konishi g A _ Y;intro V h;rw [←cyclic_residual];exact W V h
end AdS5CFT4.Perturbative.SO6
#print axioms AdS5CFT4.Perturbative.SO6.effective_link
#print axioms AdS5CFT4.Perturbative.SO6.konishi_graphs
