import AdS5CFT4.Protected.IIBFirstMassiveOddBlock
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The actual one-form and three-form Clifford maps span every
8 by 8 mixed chiral spinor block. The count 8+56 is derived from an
orthogonal positive metric and exact linear basis, not a dimension
coincidence. Covariant rotations are constructed separately. -/
noncomputable section
namespace AdS5CFT4.Protected.IIBMassive
open Matrix Finset
open scoped Classical

def blockRead(A:OddBlade):OddBlock→ₗ[ℂ]ℂ where
 toFun C:=∑s:Half true,∑t:Half false,star (oddBlock A t s)*C t s
 map_add' C D:=by simp [Matrix.add_apply,mul_add,sum_add_distrib]
 map_smul' x C:=by
  simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  ring

lemma blockRead_basis(A B:OddBlade):blockRead A (oddBlock B)=if A=B then 8 else 0:=measured_odd_block A B

theorem independent_odd_blocks:LinearIndependent ℂ oddBlock:=by
 rw [linearIndependent_iff']
 intro s g H A HA
 have E:=congrArg (blockRead A) H
 simp only [map_sum,map_smul,blockRead_basis,map_zero] at E
 rw [show (∑i ∈ s,g i • (if A=i then (8:ℂ) else 0))=g A*8 by
    simp [smul_eq_mul,Finset.sum_ite_eq',HA,eq_comm]] at E
 exact (mul_eq_zero.mp E).resolve_right (by norm_num)

theorem block_dimension:Module.finrank ℂ OddBlock=64:=by
 change Module.finrank ℂ (Half false→Half true→ℂ)=64
 rw [Module.finrank_pi_fintype]
 simp [Module.finrank_pi,half_dimension]

def oddBasis:Module.Basis OddBlade ℂ OddBlock:=
 basisOfLinearIndependentOfCardEqFinrank' oddBlock independent_odd_blocks (actual_odd_blade_count.trans block_dimension.symm)

theorem true_odd_expansion(B:OddBlock):
 ∑A:OddBlade,(oddBasis.repr B A) • oddBlock A=B:=by
 simpa [oddBasis] using oddBasis.sum_repr B

#print axioms independent_odd_blocks
#print axioms true_odd_expansion
end AdS5CFT4.Protected.IIBMassive
