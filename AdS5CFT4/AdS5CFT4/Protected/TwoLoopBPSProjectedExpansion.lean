import AdS5CFT4.Protected.TwoLoopBPSLiteralColorWard
import AdS5CFT4.SUSY.SU2TwoLoopGeneralPairGap
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (joinEight)
open scoped Classical BigOperators
variable {R:Type*}[CommRing R] {N K:ℕ}
def joinFirstLinear(B C U V:Mat N R):Mat N R→ₗ[R]R where
 toFun A:=joinEight A B C U V
 map_add' A D:=by simp only [joinEight,mul_add,add_mul,Matrix.trace_add];ring
 map_smul' c A:=by simp only [joinEight,mul_smul_comm,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,RingHom.id_apply];ring
def joinThirdLinear(A B U V:Mat N R):Mat N R→ₗ[R]R where
 toFun C:=joinEight A B C U V
 map_add' C D:=by simp only [joinEight,mul_add,add_mul,Matrix.trace_add];ring
 map_smul' c C:=by simp only [joinEight,mul_smul_comm,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,RingHom.id_apply];ring
lemma join_first_one(B C U V:Mat N R):joinEight 1 B C U V=0:=by simp only [joinEight,Matrix.mul_one,Matrix.one_mul];ring
lemma drop_first_center(A B C U V:Mat N R)(α:R):
 joinEight (A-(α*trace A)•1) B C U V=joinEight A B C U V:=by
 change joinFirstLinear B C U V (A-(α*trace A)•1)=joinFirstLinear B C U V A
 rw [map_sub,map_smul]
 change joinEight A B C U V-(α*trace A)•joinEight 1 B C U V=_
 rw [join_first_one,smul_zero,sub_zero] <;> rfl
lemma join_bilinear_expand (A C:Ix N→Mat N R)(B U V:Mat N R)(α β:Ix N→R):
 joinEight (∑f,α f•A f) B (∑e,β e•C e) U V=
 ∑e:Ix N,∑f:Ix N,β e*α f*joinEight (A f) B (C e) U V:=by
 calc
  _=(∑e:Ix N,β e*joinEight (∑f,α f•A f) B (C e) U V):=by
   change joinThirdLinear (∑f,α f•A f) B U V (∑e,β e•C e)=_
   rw [map_sum];apply sum_congr rfl;intro e _;rw [map_smul];rfl
  _=_:=by
   apply sum_congr rfl;intro e _
   change β e*joinFirstLinear B (C e) U V (∑f,α f•A f)=_
   rw [map_sum,Finset.mul_sum]
   apply sum_congr rfl;intro f _;rw [map_smul];change β e*(α f*joinEight (A f) B (C e) U V)=_;ring
lemma markCenter_expand(a:Fin K)(q:ℕ):
 markCenter ((S (N:=N) a)^q)=∑f:Ix N,firstMark a f q•E (d f):=by
 calc
  _=(∑f:Ix N,trace (E f*markCenter ((S (N:=N) a)^q))•E (d f)):=(dualRead _).symm
  _=_:=by
   apply sum_congr rfl;rintro ⟨i,j⟩ _
   rw [Matrix.trace_mul_comm (E (i,j)) _,traceE,actual_first_mark_entry]
lemma raw_Z_expand(a:Fin K):Z (N:=N) a=∑e:Ix N,(MvPolynomial.X ((a,e):Coord K N):Poly K N)•(E e:Mat N (Poly K N)):=by
 calc
  _=(∑e:Ix N,trace (E (d e)*Z (N:=N) a)•E e):=(dualRev _).symm
  _=_:=by
   apply sum_congr rfl;rintro ⟨i,j⟩ _
   rw [Matrix.trace_mul_comm (E (d (i,j))) _,traceE];rfl
lemma br_S_expand(B:Mat N (Poly K N))(a:Fin K):
 br B (S a)=∑e:Ix N,(MvPolynomial.X ((a,e):Coord K N):Poly K N)•br B (E e):=by
 have H:br B (S a)=br B (Z a):=by
   unfold S br;rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,Matrix.one_mul];abel
 rw [H]
 change brL B (Z a)=_
 rw [raw_Z_expand,map_sum];apply sum_congr rfl;intro e _;rw [map_smul];rfl
theorem actual_cubic_gap_expand(a:Fin K)(B U V:Mat N (Poly K N))(q:ℕ):
 joinEight ((S a)^q) B (br B (S a)) U V=
 ∑e:Ix N,∑f:Ix N,X (a,e)*firstMark a f q*joinEight (E (d f)) B (br B (E e)) U V:=by
 calc
  _=joinEight (markCenter ((S a)^q)) B (br B (S a)) U V:=(drop_first_center _ _ _ _ _ (ic K N)).symm
  _=_:=by rw [markCenter_expand,br_S_expand,join_bilinear_expand]
#print axioms join_bilinear_expand
#print axioms actual_cubic_gap_expand
end AdS5CFT4.Protected.TwoLoopBPS
