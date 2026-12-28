import AdS5CFT4.Protected.GiantDoubleCofactorCount
/-! Actual square-free Gaussian inner product of the double
determinant minors. Diagonal counts and different missing-index
sets are measured by the original full N² complex probability. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor
open Finset MvPolynomial
open scoped Classical ComplexConjugate
variable {N:ℕ}

theorem double_cofactor_norm(n:ℕ)(a b c d:I (n+2))(h:a≠c)(H:b≠d):
 Gaussian.inner (doubleCofactor a b c d) (doubleCofactor a b c d)=(n.factorial:ℂ):=by
 rw [actual_double_expansion _ _ _ _ H,inner_sums]
 simp_rw [atom_inner]
 have T(p:Perm (n+2))(hp:p∈fiber2 a b c d):
  (∑q∈fiber2 a b c d,if graph2 b d p=graph2 b d q then conj (sign p)*sign q else 0)=1:=by
   rw [sum_eq_single p]
   · simp [sign_unit]
   · intro q hq ne
     have K:graph2 b d p≠graph2 b d q:=by
       intro E;exact ne (graph2_same_fiber a b c d p q (by simpa [fiber2] using hp) (by simpa [fiber2] using hq) E).symm
     simp [K]
   · intro E;exact (E hp).elim
 rw [sum_congr rfl T,sum_const,nsmul_eq_mul,mul_one,count_two n a b c d h H]

theorem different_holes(a b c d A B C D:I N)
 (H:remains a c≠remains A C∨remains b d≠remains B D):
 Gaussian.inner (doubleCofactor a b c d) (doubleCofactor A B C D)=0:=by
 by_cases h:b=d
 · subst d;rw [repeated_column];simp [Gaussian.inner]
 by_cases k:B=D
 · subst D;rw [repeated_column A B C];simp [Gaussian.inner]
 rw [actual_double_expansion _ _ _ _ h,actual_double_expansion _ _ _ _ k,inner_sums]
 simp_rw [atom_inner]
 apply sum_eq_zero;intro p hp
 apply sum_eq_zero;intro q hq
 have hp':p b=a∧p d=c:=by simpa [fiber2] using hp
 have hq':q B=A∧q D=C:=by simpa [fiber2] using hq
 have E:graph2 b d p≠graph2 B D q:=by
  intro E
  have F:=congrArg (Finset.image Prod.fst) E
  rw [graph2_row a b c d p hp'.1 hp'.2,graph2_row A B C D q hq'.1 hq'.2] at F
  have G:=congrArg (Finset.image Prod.snd) E
  rw [graph2_column,graph2_column] at G
  exact H.elim (fun h=>h F) (fun h=>h G)
 simp [E]

/-- The earlier actual twice-differentiated exterior determinant
antisymmetry applies to the full determinant by the real univ
submatrix equivalence, not by a new independent minor. -/
lemma full_minor_eq:Exterior.minor (univ:Finset (I N))=(Exterior.entries N).det:=by
 let E:(univ:Finset (I N))≃I N:=
  ⟨Subtype.val,fun i=>⟨i,mem_univ _⟩,fun _=>rfl,fun _=>rfl⟩
 unfold Exterior.minor
 exact Matrix.det_submatrix_equiv_self E _

theorem double_row_swap(a b c d:I N):
 doubleCofactor c b a d= -doubleCofactor a b c d:=by
 unfold doubleCofactor
 rw [←full_minor_eq]
 exact GiantHHL.Color.column_antisym univ c b a d
theorem double_pair_swap(a b c d:I N):
 doubleCofactor c d a b=doubleCofactor a b c d:=by
 unfold doubleCofactor
 rw [pderiv_comm (a,b) (c,d)]
theorem double_column_swap(a b c d:I N):
 doubleCofactor a d c b= -doubleCofactor a b c d:=by
 rw [double_pair_swap,double_row_swap]

lemma same_holes_cases(a c A C:I N)(h:a≠c)(k:A≠C)
 (E:remains a c=remains A C):(A=a∧C=c)∨(A=c∧C=a):=by
 have H:A=a∨A=c:=by
  have V:A∉remains A C:=by simp [remains]
  rw [←E] at V
  by_cases Y:A=c
  · exact Or.inr Y
  · exact Or.inl (by simpa [remains,Y] using V)
 have K:C=a∨C=c:=by
  have V:C∉remains A C:=by simp [remains]
  rw [←E] at V
  by_cases Y:C=c
  · exact Or.inr Y
  · exact Or.inl (by simpa [remains,Y] using V)
 rcases H with H|H <;> rcases K with K|K
 · exact (k (H.trans K.symm)).elim
 · exact Or.inl ⟨H,K⟩
 · exact Or.inr ⟨H,K⟩
 · exact (k (H.trans K.symm)).elim

#print axioms double_cofactor_norm
#print axioms different_holes
#print axioms double_column_swap
end AdS5CFT4.Protected.GiantCofactor
