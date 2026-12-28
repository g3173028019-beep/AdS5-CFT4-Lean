import AdS5CFT4.Protected.GlobalExcitedSpectrum
/-! Counting of the even two-particle SO(4) singlet at level two
of one canonical scalar tower. Distinct higher spin channels are
not assumed absent from the full theory: the invariant tensor
selection is proved using actual independent plane rotations.
Other species and interactions are explicitly not included. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.Excited
open Matrix Finset

theorem level_two_options(l n k m:ℕ)(H:l+2*n+k+2*m=2):
 (l=0∧n=0∧k=0∧m=1)∨(l=0∧n=1∧k=0∧m=0)∨
 (l=1∧n=0∧k=1∧m=0)∨
 (l=2∧n=0∧k=0∧m=0)∨(l=0∧n=0∧k=2∧m=0):=by omega

abbrev M4:=Matrix (Fin 4) (Fin 4) ℝ
def sign(i j k:Fin 4):ℝ:=if k=i∨k=j then -1 else 1
def doubleFlip(i j:Fin 4):M4:=diagonal (sign i j)

lemma flip_sign_sq(i j k:Fin 4):sign i j k^2=1:=by unfold sign;split <;>norm_num
lemma doubleFlip_orth(i j:Fin 4):(doubleFlip i j)ᵀ*doubleFlip i j=1:=by
 unfold doubleFlip
 rw [diagonal_transpose,diagonal_mul_diagonal]
 ext a b
 by_cases E:a=b
 · subst b;simp [diagonal,←pow_two,flip_sign_sq]
 · simp [diagonal,one_apply,E]

lemma double_flip_read(i j:Fin 4)(A:M4)(a b:Fin 4):
 (doubleFlip i j*A*doubleFlip i j) a b=sign i j a*A a b*sign i j b:=by
 unfold doubleFlip
 rw [Matrix.mul_diagonal,Matrix.diagonal_mul]

def isometryInvariant(A:M4):Prop:=
 (∀i j:Fin 4,i≠j→doubleFlip i j*A*doubleFlip i j=A)∧
 (∀i j:Fin 4,A i i=A j j)

/-- The diagonal-equality assumption is precisely invariance under
quarter rotations of each i,j plane. The double flips are the π
rotations in planes and remove offdiagonal elements. -/
theorem actual_singlet_tensor(A:M4)(H:isometryInvariant A):A=(A 0 0)•(1:M4):=by
 ext a b
 by_cases E:a=b
 · subst b;simpa using H.2 a 0
 · have R:∃c:Fin 4,c≠a∧c≠b:=by
     fin_cases a <;> fin_cases b <;> simp at E ⊢ <;>
       first | exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ |
         exact ⟨2,by decide,by decide⟩ | exact ⟨3,by decide,by decide⟩
   obtain ⟨c,ca,cb⟩:=R
   have L:=congrArg (fun M:M4=>M a b) (H.1 a c ca.symm)
   change (doubleFlip a c*A*doubleFlip a c) a b=A a b at L
   rw [double_flip_read] at L
   simp [sign,E,Ne.symm E,cb,Ne.symm cb] at L
   simp [Matrix.one_apply,E,show A a b=0 by linarith]

theorem traceless_no_singlet(A:M4)(H:isometryInvariant A)(T:A.trace=0):A=0:=by
 have E:=actual_singlet_tensor A H
 rw [E,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul] at T
 have Z:A 0 0=0:=by norm_num at T;linarith
 rw [E,Z,zero_smul]

#print axioms level_two_options
#print axioms actual_singlet_tensor
#print axioms traceless_no_singlet
end AdS5CFT4.Protected.GlobalQuartic.Excited
