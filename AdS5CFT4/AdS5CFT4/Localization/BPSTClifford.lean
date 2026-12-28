import AdS5CFT4.Localization.BPSTWeylSpin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Matrix.Block
/-! # The real Euclidean five-dimensional Clifford numerator
An explicit Hermitian four-spinor realization. The two Weyl blocks are
both required: a scalar K₄ profile alone is not a dilatino propagator. -/
open Matrix Complex
open scoped BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.BPSTClifford
open BPSTConnection BPSTWeylSpin
abbrev B:=Fin 2 ⊕ Fin 2
abbrev Mat:=Matrix B B ℂ
def gz:Mat:=Matrix.fromBlocks (1:M) 0 0 (-1:M)
def g (i:Fin 4):Mat:=Matrix.fromBlocks (0:M) (sig i) (bar i) 0
def lin (q:X):Mat:=∑i:Fin 4,(q i) • g i
def Y (z:ℝ) (q:X):Mat:=z • gz+lin q
def bs (q:X):M:=∑i:Fin 4,(q i:ℂ) • bar i
theorem adj (q:X):bs q=(slash q).adjugate := by
  ext i j;fin_cases i <;>fin_cases j <;>simp [bs,slash,sig,bar,Matrix.adjugate_fin_two,Fin.sum_univ_four,Matrix.one_apply] <;>ring
theorem conjugate (q:X): bs q=(slash q)ᴴ := by
  simp only [bs,slash,bar_adj,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal]
theorem blocks (z:ℝ) (q:X) :
    Y z q=Matrix.fromBlocks ((z:ℂ) • (1:M)) (slash q) (bs q) (-((z:ℂ) • (1:M))) := by
  ext i j;cases i <;>cases j <;>simp only [Y,lin,gz,g,bs,slash,Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.neg_apply,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    RCLike.real_smul_eq_coe_mul (K:=ℂ),smul_eq_mul,zero_mul,mul_zero,Finset.sum_const_zero,add_zero,zero_add,mul_neg] <;>rfl
private theorem blockI (p:ℝ) :
    Matrix.fromBlocks ((p:ℂ) • (1:M)) 0 0 ((p:ℂ) • (1:M))=p •(1:Mat) := by
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),←Matrix.fromBlocks_one,Matrix.fromBlocks_smul];simp
theorem square (z:ℝ) (q:X) : Y z q*Y z q=D z q •(1:Mat) := by
  rw [blocks,Matrix.fromBlocks_multiply,adj,Matrix.mul_adjugate,Matrix.adjugate_mul,BPSTWeylSpin.det]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul,
    neg_mul,mul_neg,neg_neg,add_neg_cancel,neg_add_cancel]
  rw [←blockI];congr 1 <;>simp [D,add_smul,pow_two,add_comm]
theorem chirality (z:ℝ) (q:X) : gz*Y z q+Y z q*gz=(2*z) • (1:Mat) := by
  rw [blocks];unfold gz;rw [Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add,←blockI]
  simp only [Matrix.one_mul,Matrix.mul_one,zero_mul,mul_zero,add_zero,zero_add,neg_mul,mul_neg,neg_neg,
    add_neg_cancel,neg_add_cancel,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 1 <;>module
theorem zz : gz*gz=(1:Mat) := by
  unfold gz;rw [Matrix.fromBlocks_multiply];simp [Matrix.fromBlocks_one]
theorem gg (i:Fin 4) : g i*g i=(1:Mat) := by
  have Q (a:Fin 3) : sig a.castSucc*(-sig a.castSucc)=1 ∧ (-sig a.castSucc)*sig a.castSucc=1 := by
    simp [quaternion_sq]
  have H : sig i*bar i=1 ∧ bar i*sig i=1 := by
    refine Fin.lastCases ?_ (fun a ↦?_) i
    · norm_num [sig,bar]
    · simpa [bar,show a.castSucc ≠(3:Fin 4) by exact Fin.castSucc_ne_last a] using Q a
  unfold g;rw [Matrix.fromBlocks_multiply];simp [H.1,H.2,Matrix.fromBlocks_one]
theorem shiftY (z:ℝ) (q:X) (i:Fin 4) (t:ℝ) : Y z (shift q i t)=Y z q+t •g i := by
  unfold Y lin;unfold shift
  simp_rw [add_smul,Finset.sum_add_distrib]
  simp [ite_smul,Finset.sum_ite_eq',add_assoc]
#print axioms square
#print axioms chirality
end AdS5CFT4.Localization.BPSTClifford


