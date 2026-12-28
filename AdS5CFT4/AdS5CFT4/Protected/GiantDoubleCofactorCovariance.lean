import AdS5CFT4.Protected.GiantDoubleCofactorGram
/-! Full exact signed two-row/two-column covariance. The exterior
delta is an actual consequence of the determinant derivatives,
including repeated rows or columns, not an independent assumed
minor distribution. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor
open Finset MvPolynomial MeasureTheory
open scoped Classical ComplexConjugate
variable {N:ℕ}

def wedgeDelta(a c A C:I N):ℂ:=(if A=a∧C=c then 1 else 0)-(if A=c∧C=a then 1 else 0)
lemma delta_same(a c:I N)(h:a≠c):wedgeDelta a c a c=1:=by simp [wedgeDelta,h]
lemma delta_reverse(a c:I N)(h:a≠c):wedgeDelta a c c a= -1:=by simp [wedgeDelta,h,Ne.symm h]
lemma delta_absent(a c A C:I N)(E:remains a c≠remains A C):wedgeDelta a c A C=0:=by
 have H:¬(A=a∧C=c):=by rintro ⟨rfl,rfl⟩;exact E rfl
 have K:¬(A=c∧C=a):=by
  rintro ⟨rfl,rfl⟩
  apply E
  ext i
  simp [remains,and_comm]
 simp [wedgeDelta,H,K]

lemma cofactor_inner_neg_right(F G:P N):Gaussian.inner F (-G)= -Gaussian.inner F G:=by
 simp [Gaussian.inner,mul_neg,integral_neg]

lemma cofactor_inner_neg_left(F G:P N):Gaussian.inner (-F) G= -Gaussian.inner F G:=by
 simp [Gaussian.inner,neg_mul,integral_neg]

theorem double_covariance(n:ℕ)(a b c d A B C D:I (n+2)):
 Gaussian.inner (doubleCofactor a b c d) (doubleCofactor A B C D)=
 (n.factorial:ℂ)*wedgeDelta a c A C*wedgeDelta b d B D:=by
 by_cases ac:a=c
 · subst c;simp [repeated_row,wedgeDelta,Gaussian.inner]
 by_cases bd:b=d
 · subst d;simp [repeated_column,wedgeDelta,Gaussian.inner]
 by_cases AC:A=C
 · subst C;simp [repeated_row,wedgeDelta,Gaussian.inner,and_comm]
 by_cases BD:B=D
 · subst D;simp [repeated_column,wedgeDelta,Gaussian.inner,and_comm]
 by_cases R:remains a c=remains A C
 · by_cases S:remains b d=remains B D
   · rcases same_holes_cases a c A C ac AC R with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
       rcases same_holes_cases b d B D bd BD S with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
     · rw [double_cofactor_norm n _ _ _ _ ac bd,delta_same _ _ ac,delta_same _ _ bd]
       ring
     · rw [double_column_swap,cofactor_inner_neg_left,double_cofactor_norm n A B C D AC BD,
         delta_same _ _ ac,delta_reverse _ _ bd]
       ring
     · rw [double_row_swap,cofactor_inner_neg_left,double_cofactor_norm n A B C D AC BD,
         delta_reverse _ _ ac,delta_same _ _ bd]
       ring
     · rw [double_pair_swap,double_cofactor_norm n A B C D AC BD,delta_reverse _ _ ac,delta_reverse _ _ bd]
       ring
   · rw [different_holes _ _ _ _ _ _ _ _ (Or.inr S),delta_absent _ _ _ _ S,mul_zero]
 · rw [different_holes _ _ _ _ _ _ _ _ (Or.inl R),delta_absent _ _ _ _ R,mul_zero,zero_mul]

#print axioms double_covariance
end AdS5CFT4.Protected.GiantCofactor
