import AdS5CFT4.SUSY.HarmonicRotationAdjoint
/-! Inverse actual site rotation from the two true creator
covariances and row orthogonality; equality on real canonical
word span gives equality on every algebraic Fock state.
Together with the measured adjoint this is a positive-norm
isometry for arbitrary boson and fermion occupations. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open scoped Classical

lemma reverse_twice_creator (θ:ℝ) (x:Leg) (v:PairFock):
    T (-θ) (T θ (createOp x v))=createOp x (T (-θ) (T θ v)) := by
  simp only [rotate_creator_eval,map_add,map_smul,smul_add,smul_smul,w_neg]
  calc
    _=(w θ x.1 false*w θ false false+w θ x.1 true*w θ false true) •
        createOp (false,x.2) (T (-θ) (T θ v))+
      (w θ x.1 false*w θ true false+w θ x.1 true*w θ true true) •
        createOp (true,x.2) (T (-θ) (T θ v)) := by module
    _=_:=by
      rw [row_orth,row_orth]
      rcases x with ⟨s,c⟩
      cases s <;> simp

lemma reverse_twice_word (θ:ℝ) (xs:List Leg):
    T (-θ) (T θ (wordVal xs))=wordVal xs := by
  induction xs with
  | nil=>simp [wordVal]
  | cons x xs IH=>rw [wordVal,reverse_twice_creator,IH]

theorem rotation_inverse (θ:ℝ):T (-θ)*T θ=1 := by
  apply basis.ext
  intro o
  change T (-θ) (T θ (basis o))=basis o
  rw [←actual_basis_word,reverse_twice_word]

theorem rotation_isometry (θ:ℝ) (u v:PairFock):
    gram (T θ u) (T θ v)=gram u v := by
  rw [rotation_Adj]
  have E:=congrArg (fun L:PairOp=>L v) (rotation_inverse θ)
  exact congrArg (gram u) E

#print axioms rotation_inverse
#print axioms rotation_isometry
end AdS5CFT4.SUSY.HarmonicPair
