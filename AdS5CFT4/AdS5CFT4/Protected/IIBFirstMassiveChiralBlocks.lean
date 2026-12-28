import AdS5CFT4.Protected.IIBFirstMassiveCliffordEight

/-! The genuine transverse chirality operator has explicit rank-eight
eigenspaces, and each of the eight Hermitian Clifford matrices is
off-diagonal between them. The full 16-dimensional spinor is also the
massive Spin(9) spinor representation. We retain its actual finite
positive Euclidean Hermitian metric, not an abstract dimension label.
-/
noncomputable section
namespace AdS5CFT4.Protected.IIBMassive
open Matrix
open AdS5CFT4.SUSY.SchurKK
open AdS5CFT4.SUSY.IIBSpin (S16 M16 aK sK)
open scoped Kronecker

def firstSign (s:Spin):ℂ:=Sum.elim (fun _=>1) (fun _=>-1) s
def chiralityPositive (s:S16):Bool:=
 match s.1,s.2 with
 | .inl _,.inl _=>true
 | .inr _,.inr _=>true
 | _,_=>false
def sign9(s:S16):ℂ:=if chiralityPositive s then 1 else -1
abbrev Half(p:Bool):= {s:S16 // chiralityPositive s=p}

lemma radial_entry(i j:Spin):(Γ 0) i j=if i=j then firstSign i else 0:=by
 rcases i with i|i <;>rcases j with j|j <;>simp [Γ,radial,firstSign,Matrix.one_apply] <;>split_ifs <;>simp_all
lemma nth_kronecker:ninth=(Γ 0) ⊗ₖ (Γ 0):=by
 unfold ninth sK aK
 rw [←Matrix.mul_kronecker_mul,mul_one,one_mul]
lemma diagonal9:ninth=Matrix.diagonal sign9:=by
 rw [nth_kronecker]
 ext i j
 rcases i with ⟨i,k⟩
 rcases j with ⟨j,l⟩
 simp only [Matrix.kronecker_apply,radial_entry,Matrix.diagonal_apply]
 rcases i with i|i <;>rcases j with j|j <;>rcases k with k|k <;>rcases l with l|l <;>
 simp [firstSign,sign9,chiralityPositive] <;>split_ifs <;>simp_all

theorem half_dimension(p:Bool):Fintype.card (Half p)=8:=by cases p <;>decide
lemma sign9_square(s:S16):sign9 s*sign9 s=1:=by unfold sign9;split <;>norm_num
lemma positive_sign(p:Bool)(s:Half p):sign9 s.val=if p then 1 else -1:=by simp [sign9,s.property]

lemma odd_entry(i:I8)(s t:S16)(h:chiralityPositive s=chiralityPositive t):gamma8 i s t=0:=by
 have E:=congrArg (fun M:M16=>M s t) (ninth_anticomm i)
 rw [diagonal9] at E
 simp only [Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.zero_apply] at E
 unfold sign9 at E
 rw [h] at E
 cases z:chiralityPositive t <;>simpa [z] using E

def block(p:Bool)(i:I8):Matrix (Half (!p)) (Half p) ℂ:=(gamma8 i).submatrix Subtype.val Subtype.val
lemma diagonal_antichiral_block(p:Bool)(i:I8)(s t:Half p):gamma8 i s.val t.val=0:=odd_entry _ _ _ (s.property.trans t.property.symm)
theorem block_adjoint(p:Bool)(i:I8)(s:Half p)(t:Half (!p)):
 (block p i)ᴴ s t=gamma8 i s.val t.val:=by
 have E:=congrArg (fun M:M16=>M s.val t.val) (hermitian8 i)
 exact E

#print axioms diagonal9
#print axioms half_dimension
#print axioms odd_entry
#print axioms block_adjoint
end AdS5CFT4.Protected.IIBMassive
