import AdS5CFT4.SUSY.StressDoubletonMixedLetters
/-! Actual two same-chirality Poincare supercharges on the
stress-multiplet highest [0,2,0] scalar in the free doubleton.
One chooses label 1 to remove (leaving the fundamental highest
component), or label 2 to insert (leaving the antifundamental
highest component). The graded tensor signs produce a Weyl
epsilon pair, with no same-site term. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
open IndexDifferential (parityOp parity_read)
def tenGen(s:Bool)(i:Fin 2):Op:=if s then Q i 1 else Qbar i 2
def tenOcc(s:Bool)(i:Fin 2):Occupation:=if s then (aStep i,leftLabels) else (bStep i,rightLabels)
def tenPhase(s:Bool):ℂ:=if s then ε1 else ε2
def tenLetter(s:Bool)(i:Fin 2):Fock:=tenGen s i Z
lemma ten_phase_square(s:Bool):tenPhase s*tenPhase s=1:=by
 cases s
 · rcases eps2_sign with h|h <;>norm_num [tenPhase,h]
 · rcases eps1_sign with h|h <;>norm_num [tenPhase,h]
theorem ten_letter_read(s:Bool)(i:Fin 2):tenLetter s i=tenPhase s • basis (tenOcc s i):=by
 cases s
 · simp only [tenLetter,tenGen,tenPhase,tenOcc,Bool.false_eq_true,if_false]
   unfold Z ε2
   rw [Qbar_basis _ _ _ _ (by decide),zero_add,show Insert.insert (2:Fin 4) labels=rightLabels by decide]
 · simp only [tenLetter,tenGen,tenPhase,tenOcc,if_true]
   unfold Z ε1 Q
   rw [Module.End.mul_apply,fAnnih_basis_present 1 _ _ (by decide),
       show labels.erase 1=leftLabels by decide,map_smul,create_basis,zero_add]
   rfl
lemma ten_letter_odd(s:Bool)(i:Fin 2):parityOp (tenLetter s i)= -tenLetter s i:=by
 rw [ten_letter_read,map_smul,parity_read]
 cases s <;>simp only [tenOcc,if_true,Bool.false_eq_true,if_false]
 · rw [show rightLabels.card=3 by decide];norm_num [smul_smul,smul_neg,neg_smul]
 · rw [show leftLabels.card=1 by decide];norm_num [smul_smul,smul_neg,neg_smul]
lemma ten_same_site_zero(s:Bool)(i j:Fin 2):tenGen s i (tenLetter s j)=0:=by
 rw [ten_letter_read,map_smul]
 cases s
 · simp only [tenGen,tenOcc,Bool.false_eq_true,if_false,Qbar,Module.End.mul_apply]
   rw [fCreate_basis,fermSign_present 2 _ (by decide),zero_smul,map_zero,smul_zero]
 · simp only [tenGen,tenOcc,if_true,Q,Module.End.mul_apply]
   rw [fAnnih_basis_absent 1 _ _ (by decide),map_zero,smul_zero]
def tenChild(s:Bool):DoubleFock:=oddTwo (tenGen s 1) (oddTwo (tenGen s 0) primary)
theorem ten_actual_raw(s:Bool):
 tenChild s=tenLetter s 1 ⊗ₜ[ℂ] tenLetter s 0-tenLetter s 0 ⊗ₜ[ℂ] tenLetter s 1:=by
 unfold tenChild primary
 rw [oddTwo_read,Z_even,←tenLetter,map_add,oddTwo_read,oddTwo_read,Z_even,ten_letter_odd,ten_same_site_zero,←tenLetter]
 simp [TensorProduct.neg_tmul]
 abel
theorem ten_actual(s:Bool):
 tenChild s=doubleBasis (tenOcc s 1,tenOcc s 0)-doubleBasis (tenOcc s 0,tenOcc s 1):=by
 rw [ten_actual_raw,ten_letter_read,ten_letter_read,
  ←TensorProduct.smul_tmul', TensorProduct.tmul_smul,smul_smul,ten_phase_square,one_smul]
 -- Rewrite the other tensor independently; the exterior phase squares to one.
 simp only [←TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,ten_phase_square,one_smul]
 simp [doubleBasis]
#print axioms ten_letter_read
#print axioms ten_same_site_zero
#print axioms ten_actual
end AdS5CFT4.SUSY.Singleton.Stress
