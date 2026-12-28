import AdS5CFT4.Perturbative.MagnonPhysicalReverse
import Mathlib.LinearAlgebra.Pi

/-! Actual Hermitian adjoints of the physical two-particle
braided residual supersymmetry generators in the original
canonical basis, not the nonunitary a=1 gauge. The unknown
overall scattering/dressing factor is not determined here. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
open Complex Finset
open scoped BigOperators ComplexConjugate

def tensorHerm(v w:Tensor):ℂ:=∑x:Ix,∑y:Ix,conj (v x y)*w x y

theorem tensorHerm_add(v w z:Tensor):tensorHerm (v+w) z=tensorHerm v z+tensorHerm w z:=by
  unfold tensorHerm
  simp_rw [Pi.add_apply,map_add,add_mul,sum_add_distrib]
theorem tensorHerm_smul(c:ℂ)(v w:Tensor):tensorHerm (c•v) w=conj c*tensorHerm v w:=by
  unfold tensorHerm
  simp_rw [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,←mul_sum]

def qPhys(g p q:ℝ)(i j:Bool):Tensor→Tensor:=
  braided (Up p) (qmap (Ap g p) (Bp g p) i j) (qmap (Ap g q) (Bp g q) i j)
def sPhys(g p q:ℝ)(j i:Bool):Tensor→Tensor:=
  braided (Up p)⁻¹ (smap (Cp g p) (Dp g p) j i) (smap (Cp g q) (Dp g q) j i)

theorem Up_conj(p:ℝ):conj (Up p)=(Up p)⁻¹:=by
  unfold Up
  rw [←negative_marker]
  unfold phase
  rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  congr 1
  ring

-- This finite calculation uses the exact graded sign of the
-- second site, including when the first slot is fermionic.
theorem braided_hermitian_adjoint(a b A B U:ℂ)(i j:Bool)(v w:Tensor):
    tensorHerm (braided U (qmap a b i j) (qmap A B i j) v) w=
      tensorHerm v (braided (conj U) (smap (conj b) (conj a) j i) (smap (conj B) (conj A) j i) w):=by
  cases i <;>cases j <;>
    simp [tensorHerm,Fintype.sum_prod_type,Fintype.sum_bool,braided,qmap,smap,δ,sg,map_mul] <;>ring

theorem physical_hermitian_adjoint(g p q:ℝ)(i j:Bool)(v w:Tensor):
    tensorHerm (qPhys g p q i j v) w=tensorHerm v (sPhys g p q j i w):=by
  unfold qPhys sPhys Cp Dp
  rw [←Up_conj]
  exact braided_hermitian_adjoint _ _ _ _ _ _ _ _ _

theorem tensorHerm_conj(v w:Tensor):conj (tensorHerm v w)=tensorHerm w v:=by
  unfold tensorHerm
  simp_rw [map_sum,map_mul,conj_conj]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem physical_hermitian_adjoint_rev(g p q:ℝ)(i j:Bool)(v w:Tensor):
    tensorHerm (sPhys g p q j i v) w=tensorHerm v (qPhys g p q i j w):=by
  have E:=congrArg conj (physical_hermitian_adjoint g p q i j w v)
  simpa only [tensorHerm_conj] using E.symm

theorem physical_intertwinesQ(g p q:ℝ)(i j:Bool)(v:Tensor):
    normalizedPhysical g p q (qPhys g p q i j v)=qPhys g q p i j (normalizedPhysical g p q v):=
  (actual_physical_QS g p q _ i j v).1
theorem physical_intertwinesS(g p q:ℝ)(i j:Bool)(v:Tensor):
    normalizedPhysical g p q (sPhys g p q j i v)=sPhys g q p j i (normalizedPhysical g p q v):=
  (actual_physical_QS g p q _ i j v).2

#print axioms physical_hermitian_adjoint
#print axioms physical_hermitian_adjoint_rev
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
