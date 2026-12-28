import AdS5CFT4.SUSY.HarmonicMeasuredGram
/-! Actual SO(2) angular transformation has its inverse-sign
adjoint on the full positive Fock Gram. Derived from the
literal creator and annihilator covariance and true vacuum,
not from finite coefficient symmetry or assumed unitarity. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open scoped Classical

lemma w_star (θ:ℝ) (p q:Bool):star (w θ p q)=w θ p q := by
  cases p <;> cases q <;> simp [w,Complex.star_def,←Complex.ofReal_cos,←Complex.ofReal_sin]

lemma w_neg (θ:ℝ) (p q:Bool):w (-θ) p q=w θ q p := by
  cases p <;> cases q <;> simp [w,←Complex.ofReal_cos,←Complex.ofReal_sin]

lemma rotate_creator_eval (θ:ℝ) (x:Leg) (v:PairFock):
    T θ (createOp x v)=w θ x.1 false • createOp (false,x.2) (T θ v)+
      w θ x.1 true • createOp (true,x.2) (T θ v) :=
  congrArg (fun L:PairOp=>L v) (actual_creator_rot θ x)

lemma rotate_annihilator_eval (θ:ℝ) (x:Leg) (v:PairFock):
    annihilateOp x (T θ v)=w θ false x.1 • T θ (annihilateOp (false,x.2) v)+
      w θ true x.1 • T θ (annihilateOp (true,x.2) v) := by
  obtain ⟨s,c⟩:=x
  cases c with
  | a i=>exact congrArg (fun L:PairOp=>L v) (annihilator_bos_rotation θ s (.inl i))
  | b i=>exact congrArg (fun L:PairOp=>L v) (annihilator_bos_rotation θ s (.inr i))
  | c i=>exact congrArg (fun L:PairOp=>L v) (annihilator_ferm_rotation θ s i)

lemma vacuum_gram_rot_word (θ:ℝ) (xs:List Leg):
    gram vacuum (T θ (wordVal xs))=gram vacuum (wordVal xs) := by
  cases xs with
  | nil=>simp [wordVal]
  | cons x xs=>
    simp only [wordVal,rotate_creator_eval,gram_add_right,gram_smul_right,gram_vacuum_create,
      mul_zero,add_zero]

lemma vacuum_gram_rot (θ:ℝ) (v:PairFock):gram vacuum (T θ v)=gram vacuum v := by
  have H:(gramRight vacuum).comp (T θ)=gramRight vacuum:=by
    apply basis.ext
    intro o
    change gram vacuum (T θ (basis o))=gram vacuum (basis o)
    rw [←actual_basis_word]
    exact vacuum_gram_rot_word θ _
  exact LinearMap.congr_fun H v

theorem rotation_Adj (θ:ℝ):Adj (T θ) (T (-θ)) := by
  apply adjoint_from_words
  intro xs
  induction xs with
  | nil=>intro v;simp only [wordVal,rotated_vacuum,vacuum_gram_rot]
  | cons x xs IH=>
    intro v
    rw [wordVal,rotate_creator_eval,gram_add_left,gram_smul_left,gram_smul_left,w_star,w_star,
      creator_Adj,creator_Adj,IH,IH]
    rw [←gram_smul_right,←gram_smul_right,←gram_add_right,←w_neg θ false x.1,←w_neg θ true x.1,
      ←rotate_annihilator_eval,creator_Adj]

#print axioms rotation_Adj
end AdS5CFT4.SUSY.HarmonicPair
