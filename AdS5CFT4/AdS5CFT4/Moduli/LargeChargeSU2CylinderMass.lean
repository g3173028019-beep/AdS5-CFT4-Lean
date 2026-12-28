import AdS5CFT4.Moduli.LargeChargeSU2CylinderMagnon
noncomputable section
namespace AdS5CFT4.Moduli.LargeChargeSU2Cylinder
open Real Matrix
open scoped BigOperators
/-- Selected original matrix commutator term, continuation of complex conjugate product. -/
def massTerm(z b x y w:ℝ):ℝ:=2*Matrix.trace ((comm b (X x y w))ᵀ*comm z (X x y w))
theorem actual_massTerm(z b x y w:ℝ):massTerm z b x y w=8*z*b*(y^2+w^2):=by
  have E(t:ℝ):comm t (X x y w)= !![0,2*t*y;-2*t*w,0]:=by
    ext i j;fin_cases i <;> fin_cases j <;> norm_num [comm,X,D,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  unfold massTerm
  rw [E b,E z]
  norm_num [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

#print axioms actual_massTerm
end AdS5CFT4.Moduli.LargeChargeSU2Cylinder
