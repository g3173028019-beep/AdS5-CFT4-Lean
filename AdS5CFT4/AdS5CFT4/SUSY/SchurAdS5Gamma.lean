import AdS5CFT4.SUSY.Lorentz
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic
/-! Five-dimensional Euclidean tangent Clifford matrices using the
actual already verified 4d Weyl/Pauli blocks. Radial is index 0; the four
other tangent labels are physical AdS5 coordinates, unlike internal
SU(4) Clifford labels. The two radial eigenspaces are explicit. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurKK
open Matrix
abbrev Two:=Fin 2
abbrev Spin:=Two⊕Two
abbrev Mat:=Matrix Spin Spin ℂ
def sig:Fin 3→Bispinor:=![pauli ⟨0,1,0,0⟩,pauli ⟨0,0,1,0⟩,pauli ⟨0,0,0,1⟩]
def radial:Mat:=fromBlocks 1 0 0 (-1)
def off(j:Fin 3):Mat:=fromBlocks 0 (sig j) (sig j) 0
def fourth:Mat:=fromBlocks 0 ((-Complex.I) • (1:Bispinor)) (Complex.I • (1:Bispinor)) 0
def Γ:Fin 5→Mat:=![radial,off 0,off 1,off 2,fourth]
lemma sig_cliff(j k:Fin 3):sig j*sig k+sig k*sig j=(if j=k then (2:ℂ) • (1:Bispinor) else 0):=by
 fin_cases j <;>fin_cases k <;>ext a b <;>fin_cases a <;>fin_cases b <;>
   norm_num [sig,pauli,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two,Complex.I_mul_I]
lemma sig_square(j:Fin 3):sig j*sig j=1:=by
 have H:=sig_cliff j j
 simp [two_smul] at H
 apply Matrix.ext;intro a b
 have E:=congrArg (fun X:Bispinor=>X a b) H
 simp [Matrix.add_apply] at E
 linear_combination E/2
lemma gamma_square(i:Fin 5):Γ i*Γ i=1:=by
 fin_cases i <;>simp [Γ,radial,off,fourth,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one, sig_square,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]
theorem gamma_cliff(i j:Fin 5):
 Γ i*Γ j+Γ j*Γ i=(if i=j then (2:ℂ) • (1:Mat) else 0):=by
 by_cases H:i=j
 · subst j;rw [gamma_square];simp [two_smul]
 · fin_cases i <;>fin_cases j <;>simp at H
   all_goals
    simp [Γ,radial,off,fourth,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add,Matrix.fromBlocks_one,
      Matrix.fromBlocks_zero,sig_cliff,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]
theorem gamma_anti {i j:Fin 5}(H:i≠j):Γ i*Γ j= -(Γ j*Γ i):=by
 have T:=gamma_cliff i j;rw [if_neg H] at T;exact eq_neg_of_add_eq_zero_left T
def Pr(p:ℂ):Mat:=(1/2:ℂ) • (1+p • Γ 0)
/-- Explicit rank-two projectors, not just formal eigenspace names. -/
theorem projector_blocks:
 Pr 1=fromBlocks 1 0 0 0 ∧ Pr (-1)=fromBlocks 0 0 0 1:=by
 unfold Pr;constructor <;>ext i j <;>rcases i with i|i <;>rcases j with j|j <;>
  fin_cases i <;>fin_cases j <;>norm_num [Γ,radial,Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply]
#print axioms gamma_cliff
#print axioms gamma_anti
#print axioms projector_blocks
end AdS5CFT4.SUSY.SchurKK
