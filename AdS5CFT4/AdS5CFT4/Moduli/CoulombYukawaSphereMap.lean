import AdS5CFT4.Moduli.CoulombTwoChargeMatrix
import AdS5CFT4.SUSY.ScalarSpinExact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.NormedSpace
/-! The actual normalized chiral Yukawa mass map of a single
Coulomb root onto the antisymmetric determinant-one unitary
matrices. It is the previously checked real six of SU4,
not an independently introduced topological target. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding
open SUSY.Scalar SUSY.MassiveRest TwoCharge Matrix
open scoped Matrix InnerProductSpace Matrix.Norms.Elementwise

def massLinear:E6→ₗ[ℝ] FourByFour:=scalarEmbedding.comp coords.toLinearMap
def massMap(x:E6):FourByFour:=massLinear x

theorem actual_map(x:E6):massMap x=pack (coords x):=rfl

theorem actual_Coulomb_mass_read(d:RealSix):massMap (coords.symm (groupSix d))=rho d:=by
  rw [actual_map,LinearEquiv.apply_symm_apply]
  rfl

theorem mass_unitary {x:E6}(hx:‖x‖=1):
    massMap x∈Matrix.unitaryGroup (Fin 4) ℂ:=by
  rw [actual_map]
  apply pack_unitary
  rw [metric_norm_sq,hx]
  norm_num

theorem mass_special_unitary {x:E6}(hx:‖x‖=1):
    massMap x∈Matrix.specialUnitaryGroup (Fin 4) ℂ:=by
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  refine ⟨mass_unitary hx,?_⟩
  rw [actual_map,determinant_pack,metric_norm_sq,hx]
  norm_num

theorem actual_skew(x:E6):(massMap x).transpose= -massMap x:=by
  rw [actual_map]
  exact (pack_reality _).1

theorem actual_mass_derivative(x:E6):
    HasFDerivAt massMap massLinear.toContinuousLinearMap x:=
  massLinear.toContinuousLinearMap.hasFDerivAt

def leftMaurer(n v:E6):FourByFour:=(massMap n)ᴴ*massMap v
def rightMaurer(n v:E6):FourByFour:=massMap v*(massMap n)ᴴ

theorem actual_pullback(n v:E6):
    (massMap n)ᴴ*(fderiv ℝ massMap n v)=leftMaurer n v:=by
  rw [(actual_mass_derivative n).fderiv]
  rfl

theorem mass_clifford(x y:E6):
    massMap x*(massMap y)ᴴ+massMap y*(massMap x)ᴴ=
      (2*(inner ℝ x y:ℂ)) • (1:FourByFour):=by
  simp only [actual_map,real_inner_metric]
  exact yukawa_clifford _ _

theorem right_clifford(x y:E6):
    (massMap x)ᴴ*massMap y+(massMap y)ᴴ*massMap x=
      (2*(inner ℝ x y:ℂ)) • (1:FourByFour):=by
  have conjSkew(z:E6):((massMap z)ᴴ).transpose= -(massMap z)ᴴ:=by
    rw [←Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,actual_skew,Matrix.conjTranspose_neg]
  have H:=congrArg Matrix.transpose (mass_clifford x y)
  simp only [Matrix.transpose_add,Matrix.transpose_mul,actual_skew,conjSkew,neg_mul_neg,
    Matrix.transpose_smul,Matrix.transpose_one] at H
  simpa only [add_comm] using H

#print axioms mass_special_unitary
#print axioms actual_mass_derivative
#print axioms actual_pullback
#print axioms right_clifford
end AdS5CFT4.Moduli.YukawaWinding
