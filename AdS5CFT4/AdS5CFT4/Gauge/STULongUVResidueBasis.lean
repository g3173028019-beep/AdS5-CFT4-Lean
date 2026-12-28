import AdS5CFT4.Gauge.STULongUVHatResidue
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! An exact basis for the physical UV residue. It retains the
three actual boundary metric components and the physical
scalar/electric logarithmic source coefficients. A free
positive small scaling makes the nilpotent part arbitrarily
small without changing the physical equations. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex
def uvBasis(s p e:ℂ)(a:State15):State15:=
  ![a 0,a 1,a 2,e*(4*a 3+a 4)/2,-(2*a 3+a 4)/2-soundSource s p a/24,
    e*a 5,-2*a 5-a 6,e*a 7,-2*a 7-a 8,e*a 9,a 10,e*a 11,a 12,e*a 13,a 14]
def uvBasisInv(s p e:ℂ)(z:State15):State15:=
  let b0:=z 3/e
  let b2:=z 4+soundSource s p z/24
  ![z 0,z 1,z 2,b0+b2,-2*b0-4*b2,z 5/e,-2*(z 5/e)-z 6,z 7/e,-2*(z 7/e)-z 8,
    z 9/e,z 10,z 11/e,z 12,z 13/e,z 14]
theorem uv_basis_add(s p e aa bb:ℂ)(a b:State15):
    uvBasis s p e (linState aa bb a b)=linState aa bb (uvBasis s p e a) (uvBasis s p e b):=by
  funext i;fin_cases i <;>norm_num [uvBasis,soundSource,linState] <;>ring
theorem uv_basis_inv_add(s p e aa bb:ℂ)(a b:State15):
    uvBasisInv s p e (linState aa bb a b)=linState aa bb (uvBasisInv s p e a) (uvBasisInv s p e b):=by
  funext i;fin_cases i <;>norm_num [uvBasisInv,soundSource,linState] <;>ring
theorem uv_basis_left(s p e:ℂ)(en:e≠0)(a:State15):
    uvBasisInv s p e (uvBasis s p e a)=a:=by
  funext i;fin_cases i <;>norm_num [uvBasisInv,uvBasis,soundSource] <;>field_simp [en] <;>ring
theorem uv_basis_right(s p e:ℂ)(en:e≠0)(a:State15):
    uvBasis s p e (uvBasisInv s p e a)=a:=by
  funext i;fin_cases i <;>norm_num [uvBasisInv,uvBasis,soundSource] <;>field_simp [en] <;>ring
def uvDiag(z:State15):State15:=![0,0,0,0,2*z 4,0,0,0,0,0,0,0,0,0,0]
def uvNil(s p:ℂ)(z:State15):State15:=![0,0,0,soundSource s p z/12,0,z 6,0,z 8,0,-z 10,0,-z 12,0,-z 14,0]
theorem uv_nil_linear(s p aa bb:ℂ)(a b:State15):
    uvNil s p (linState aa bb a b)=linState aa bb (uvNil s p a) (uvNil s p b):=by
  funext i;fin_cases i <;>norm_num [uvNil,soundSource,linState] <;>ring
theorem actual_uv_residue_basis(s p e:ℂ)(a:State15):
    uvBasis s p e (uvLimitRHS s p a)=uvDiag (uvBasis s p e a)+e • uvNil s p (uvBasis s p e a):=by
  funext i
  fin_cases i <;>norm_num [uvBasis,uvLimitRHS,uvDiag,uvNil,soundSource,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring
def uvBasisL(s p e:ℂ):State15→ₗ[ℂ]State15 where
  toFun:=uvBasis s p e
  map_add' a b:=by simpa only [combo_add] using uv_basis_add s p e 1 1 a b
  map_smul' c a:=by simpa only [combo_smul,RingHom.id_apply] using uv_basis_add s p e c 0 a 0
def uvBasisInvL(s p e:ℂ):State15→ₗ[ℂ]State15 where
  toFun:=uvBasisInv s p e
  map_add' a b:=by simpa only [combo_add] using uv_basis_inv_add s p e 1 1 a b
  map_smul' c a:=by simpa only [combo_smul,RingHom.id_apply] using uv_basis_inv_add s p e c 0 a 0
def uvNilL(s p:ℂ):State15→ₗ[ℂ]State15 where
  toFun:=uvNil s p
  map_add' a b:=by simpa only [combo_add] using uv_nil_linear s p 1 1 a b
  map_smul' c a:=by simpa only [combo_smul,RingHom.id_apply] using uv_nil_linear s p c 0 a 0
def uvBasisC(s p e:ℂ):State15→L[ℂ]State15:=(uvBasisL s p e).toContinuousLinearMap
def uvBasisInvC(s p e:ℂ):State15→L[ℂ]State15:=(uvBasisInvL s p e).toContinuousLinearMap
def uvNilC(s p:ℂ):State15→L[ℂ]State15:=(uvNilL s p).toContinuousLinearMap
theorem uv_basis_c_read(s p e:ℂ)(a:State15):uvBasisC s p e a=uvBasis s p e a:=rfl
theorem uv_basis_inv_c_read(s p e:ℂ)(a:State15):uvBasisInvC s p e a=uvBasisInv s p e a:=rfl
theorem uv_nil_c_read(s p:ℂ)(a:State15):uvNilC s p a=uvNil s p a:=rfl
#print axioms uv_basis_left
#print axioms actual_uv_residue_basis
end AdS5CFT4.Gauge.STULongDual
