import AdS5CFT4.Moduli.CoulombCubicTriangle
import AdS5CFT4.Moduli.OrbitSpace
/-! Remove the common U(1) center in the actual three-root cubic
example. The nonzero interaction persists entirely in traceless
SU(3) Hermitian fields, with unchanged physical separated roots. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombInteraction
open Matrix Finset
open scoped BigOperators Matrix
def triXc:Positions 3:=fun a I=>triX a I-(∑b:Fin 3,triX b I)/3
theorem triXc_zero_sum(I:Fin 6):(∑a:Fin 3,triXc a I)=0:=by
  unfold triXc
  rw [sum_sub_distrib]
  simp
  ring
theorem triXc_displacement(a b:Fin 3)(I:Fin 6):
    displacement triXc a b I=displacement triX a b I:=by
  unfold displacement triXc;ring
theorem triY_traceless(I:Fin 6):(triY I).trace=0:=by
  unfold triY
  split_ifs <;>norm_num [triU,triV,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
theorem actual_traceless_field (t:ℝ)(I:Fin 6):
    (shiftedScalars triXc triY t I).trace=0:=by
  unfold shiftedScalars
  rw [trace_add,trace_smul,triY_traceless,smul_zero,add_zero]
  unfold diagonalScalars
  rw [trace_diagonal,←Complex.ofReal_sum,triXc_zero_sum,Complex.ofReal_zero]
theorem actual_centered_transverse (a b:Fin 3):
    longitudinal (displacement triXc a b) (fun I=>triY I a b)=0:=by
  have eq:displacement triXc a b=displacement triX a b:=funext (triXc_displacement a b)
  rw [eq]
  exact actual_transverse_roots a b
theorem true_centered_cubic:rawCubic triXc triY= -8:=by
  rw [actual_root_cubic,←true_triangular_cubic,actual_root_cubic]
  simp_rw [triXc_displacement]
theorem actual_traceless_three_root_asymmetry (t:ℝ):
    scalarPotential 1 (shiftedScalars triXc triY t)-
      scalarPotential 1 (shiftedScalars triXc triY (-t))= -8*t^3:=by
  rw [actual_potential_polynomial 1 triXc triY_hermitian,
      actual_potential_polynomial 1 triXc triY_hermitian]
  unfold cubicCoefficient
  rw [true_centered_cubic]
  norm_num
  ring
#print axioms triXc_zero_sum
#print axioms actual_traceless_field
#print axioms true_centered_cubic
#print axioms actual_traceless_three_root_asymmetry
end AdS5CFT4.Moduli.CoulombInteraction
