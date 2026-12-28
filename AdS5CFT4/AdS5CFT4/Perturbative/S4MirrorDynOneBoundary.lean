import AdS5CFT4.Perturbative.S4MirrorDynOneRegular
import AdS5CFT4.Perturbative.S4MirrorOneResidueCheck
/-! The Q=1 exception is the previously verified filled oneKernel.
At each of its four true upper poles, the rational expression agrees
with this filled kernel on a genuine punctured neighborhood. The
general positive-family residue is exactly the independently computed
Q=1 Cauchy atom residue, including its phase and normalization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Filter Finset
open scoped Topology
set_option backward.isDefEq.respectTransparency true
theorem pole_one_eq(i:Fin 4):polePlus 1 (root4 i)=dynPole i:=by
  fin_cases i <;>simp [polePlus,root4,dynPole,dynMode] <;>ring
theorem one_residue_independent_match(i:Fin 4):plusRes 1 (root4 i)=dynRes i:=by
  have E:=actual_plus_residue 1 (by norm_num) (by norm_num) i
  have L:=E.congr' (by
    filter_upwards [one_eventual_rational i] with z Z
    change (z-polePlus 1 (root4 i))*rationalKernel 1 z=(z-polePlus 1 (root4 i))*oneKernel z
    rw [Z])
  norm_num at L
  rw [pole_one_eq i] at L
  exact tendsto_nhds_unique L (actual_dyn_residue i)
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.one_residue_independent_match
