import AdS5CFT4.SUSY.SchurAdS5Gamma
/-! Six Euclidean ambient Clifford matrices for the round unit S5. The
intrinsic spin representation is one ambient chiral half, not all eight
components independently. The product of two ambient gammas preserves it. -/
noncomputable section
namespace AdS5CFT4.SUSY.SphereSpin
open Matrix
abbrev Spin6:=SchurKK.Spin⊕SchurKK.Spin
abbrev Mat6:=Matrix Spin6 Spin6 ℂ
abbrev Mat4:=SchurKK.Mat
def lift (A:Mat4):Mat6:=fromBlocks 0 A A 0
def sixth:Mat6:=fromBlocks 0 ((-Complex.I) • (1:Mat4)) (Complex.I • (1:Mat4)) 0
def γ:Fin 6→Mat6:=Fin.lastCases sixth (fun i=>lift (SchurKK.Γ i))
lemma gamma_last:γ (Fin.last 5)=sixth:=by
 exact Fin.lastCases_last
lemma gamma_cast(i:Fin 5):γ i.castSucc=lift (SchurKK.Γ i):=by
 simp [γ]
def χ:Mat6:=fromBlocks 1 0 0 (-1)
lemma lift_cliff(i j:Fin 5):
 lift (SchurKK.Γ i)*lift (SchurKK.Γ j)+lift (SchurKK.Γ j)*lift (SchurKK.Γ i)=
 (if i=j then (2:ℂ) • (1:Mat6) else 0):=by
 by_cases H:i=j
 · subst j
   simp [lift,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add,Matrix.fromBlocks_one,
     SchurKK.gamma_square,Matrix.fromBlocks_smul,two_smul]
 · have E:=SchurKK.gamma_cliff i j
   rw [if_neg H] at E
   simp [H,lift,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add,Matrix.fromBlocks_zero,E]
lemma last_square:sixth*sixth=1:=by
 simp [sixth,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]
lemma lift_last (A:Mat4):lift A*sixth+sixth*lift A=0:=by
 simp [lift,sixth,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add,Matrix.fromBlocks_zero,smul_mul_assoc,mul_smul_comm]
theorem cliff(i j:Fin 6):γ i*γ j+γ j*γ i=(if i=j then (2:ℂ) • (1:Mat6) else 0):=by
 refine Fin.lastCases ?_ (fun i=>?_) i <;> refine Fin.lastCases ?_ (fun j=>?_) j
 · rw [gamma_last,last_square,if_pos rfl,two_smul]
 · rw [gamma_last,gamma_cast,if_neg (Ne.symm (Fin.castSucc_ne_last j)),add_comm]
   exact lift_last _
 · rw [gamma_last,gamma_cast,if_neg (Fin.castSucc_ne_last i)]
   exact lift_last _
 · rw [gamma_cast,gamma_cast]
   simpa using lift_cliff i j
theorem square(i:Fin 6):γ i*γ i=1:=by
 have H:=cliff i i
 simp [two_smul] at H
 ext a b
 have E:=congrArg (fun X:Mat6=>X a b) H
 simp [Matrix.add_apply] at E
 linear_combination E/2
theorem chiralitySquare:χ*χ=1:=by
 simp [χ,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
theorem chiralityAnti(i:Fin 6):χ*γ i= -(γ i*χ):=by
 refine Fin.lastCases ?_ (fun j=>?_) i
 · rw [gamma_last]
   simp [χ,sixth,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg]
 · rw [gamma_cast]
   simp [χ,lift,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg]
#print axioms cliff
#print axioms chiralityAnti
end AdS5CFT4.SUSY.SphereSpin
