import AdS5CFT4.SUSY.ScalarRotation
import AdS5CFT4.Protected.KonishiN1ClassicalEOM
/-! Selected N=4→N=1 embedding for the scalar Konishi 84 candidate.
A literal SU4 matrix conjugates two of the actual three complex
scalar directions while keeping the third. In this rotated N=1
description Z0 is chiral and Z1,Z2 antichiral. The classical
superspace component laws (chiral D²Z0|=−4F0 and annihilation of
the antichiral bottoms by this chiral odd doublet) are explicit
physical input. The auxiliary equation below follows instead from
the actual rotated matrix-trace superpotential variation. Quantum
Konishi anomaly terms are not set to zero at arbitrary coupling. -/
noncomputable section
namespace AdS5CFT4.SUSY.Konishi84
open AdS5CFT4.SUSY.Scalar
open Matrix
open scoped Matrix
def flipTwo:FourByFour:=!![0,1,0,0; -1,0,0,0; 0,0,0,-1; 0,0,1,0]
theorem flipTwo_unitary:flipTwo∈Matrix.unitaryGroup (Fin 4) ℂ:=by
 apply Matrix.mem_unitaryGroup_iff.mpr
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [flipTwo,Matrix.mul_apply,Matrix.conjTranspose_apply,
   Fin.sum_univ_four,Matrix.one_apply]
theorem flipTwo_det:flipTwo.det=1:=by
 rw [Matrix.det_succ_row_zero]
 norm_num [flipTwo,Matrix.det_fin_three,Fin.sum_univ_four]
 have H:Fin.succAbove (1:Fin 4) (2:Fin 3)=3:=by decide
 rw [H];norm_num
theorem flipTwo_SU4:flipTwo∈Matrix.specialUnitaryGroup (Fin 4) ℂ:=
 Matrix.mem_specialUnitaryGroup_iff.mpr ⟨flipTwo_unitary,flipTwo_det⟩
theorem flipTwo_scalars(z:Three):
 transform flipTwo (pack z)=pack ![z 0,star (z 1),star (z 2)]:=by
 ext i j;fin_cases i <;>fin_cases j <;>simp [transform,flipTwo,pack,Matrix.mul_apply,Matrix.transpose_apply,
   Fin.sum_univ_four]
abbrev CM(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def comm {N:ℕ}(X Y:CM N):CM N:=X*Y-Y*X
/-- With the literal trace order, Hermitian conjugation reverses
the cubic commutator. The anti-superpotential sign is measured. -/
theorem rotated_antiW{N:ℕ}(g:ℝ)(Z X Y:CM N):
 star ((g:ℂ)*Matrix.trace (Z*comm Xᴴ Yᴴ))=
 -(g:ℂ)*Matrix.trace (Zᴴ*comm X Y):=by
 unfold comm
 simp only [star_mul,Complex.star_def,Complex.conj_ofReal,←Matrix.trace_conjTranspose,
   Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose]
 rw [Matrix.trace_mul_comm]
 rw [show Y*X-X*Y= -(X*Y-Y*X) by abel,mul_neg,Matrix.trace_neg]
 ring
/-- Explicit affine response to independent variation of the
conjugate auxiliary field H. Terms not depending on bar F are
spectators. The coefficient −g follows from rotated_antiW. -/
def auxSector{N:ℕ}(g:ℝ)(F Fbar X Y:CM N):ℂ:=
 Matrix.trace (Fbar*F)-(g:ℂ)*Matrix.trace (Fbar*comm X Y)
theorem aux_variation{N:ℕ}(g:ℝ)(F Fbar X Y H:CM N)(t:ℂ):
 auxSector g F (Fbar+t • H) X Y-auxSector g F Fbar X Y=
 t*Matrix.trace (H*(F-(g:ℂ) • comm X Y)):=by
 unfold auxSector
 simp only [add_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,
   mul_sub,Matrix.mul_smul,Matrix.trace_sub]
 ring
lemma trace_test_separates{N:ℕ}(F:CM N)(h:∀H:CM N,Matrix.trace (H*F)=0):F=0:=by
 ext i j
 have E:=h (Matrix.single j i (1:ℂ))
 have R:Matrix.trace (Matrix.single j i (1:ℂ)*F)=F i j:=by
  unfold Matrix.trace
  simp only [Matrix.diag_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk;simp [Matrix.single_mul_apply_of_ne _ _ _ _ _ hk]
  · simp
 rw [R] at E
 exact E
theorem auxiliary_equation{N:ℕ}(g:ℝ)(F Fbar X Y:CM N):
 (∀H:CM N,auxSector g F (Fbar+H) X Y=auxSector g F Fbar X Y)↔
 F=(g:ℂ) • comm X Y:=by
 constructor
 · intro h
   have D:F-(g:ℂ) • comm X Y=0:=by
    apply trace_test_separates
    intro H
    have E:=aux_variation g F Fbar X Y H 1
    rw [one_smul,h,sub_self,one_mul] at E
    exact E.symm
   exact sub_eq_zero.mp D
 · intro h H
   subst F
   have E:=aux_variation g ((g:ℂ) • comm X Y) Fbar X Y H 1
   rw [one_smul,sub_self,mul_zero,Matrix.trace_zero,mul_zero] at E
   exact sub_eq_zero.mp E
#print axioms flipTwo_SU4
#print axioms flipTwo_scalars
#print axioms rotated_antiW
#print axioms aux_variation
#print axioms auxiliary_equation
end AdS5CFT4.SUSY.Konishi84
