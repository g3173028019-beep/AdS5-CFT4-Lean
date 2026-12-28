import AdS5CFT4.Moduli.CoulombJointMassVertex
/-! Equal elementary W mass multisets need not determine the
color-selected three-leg joint mass distribution. The explicit
rank-six example uses the actual finite triple color trace and
the same previously verified physical W masses. -/
noncomputable section
namespace AdS5CFT4.Moduli.DistanceGeometry
open AdS5CFT4.Moduli.StaticForce
open Finset
open scoped BigOperators

theorem actual_A_joint:jointRead 1 (lineVac aLine)=38987280:=by
  rw [true_line_joint]
  norm_num [aLine,Fin.sum_univ_succ]

theorem actual_B_joint:jointRead 1 (lineVac bLine)=41648400:=by
  rw [true_line_joint]
  norm_num [bLine,Fin.sum_univ_succ]

theorem mass_degenerate_joint_distinct:
    (massRead aLine).Perm (massRead bLine) ∧
    jointRead 1 (lineVac aLine)≠jointRead 1 (lineVac bLine):=by
  refine ⟨identical_unlabelled_masses,?_⟩
  rw [actual_A_joint,actual_B_joint]
  norm_num

#print axioms actual_A_joint
#print axioms actual_B_joint
#print axioms mass_degenerate_joint_distinct
end AdS5CFT4.Moduli.DistanceGeometry
