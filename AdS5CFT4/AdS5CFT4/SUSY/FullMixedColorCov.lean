import AdS5CFT4.SUSY.SL2FiniteHermitianColor
/-! The exact finite-color four-leg coefficient is an invariant
adjoint tensor. General coefficient transfer below reindexes a
color Gauss insertion through an actual sum, not through
commutative matrix-letter multiplication. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators Matrix
open SL2Finite (Ix Mat E d br color)
def rotate{N:ℕ}{V:Type*}[AddGroup V](a b:Fin N)(f:Ix N→V)(r:Ix N):V:=
 (if b=r.1 then f (a,r.2) else 0)-(if a=r.2 then f (r.1,b) else 0)
theorem rotate_transfer{N:ℕ}{V:Type*}[AddCommGroup V][Module ℂ V]
 (a b:Fin N)(c:Ix N→ℂ)(f:Ix N→V):
 (∑r:Ix N,c r • rotate a b f r)=∑r:Ix N,rotate b a c r • f r:=by
 simp only [Fintype.sum_prod_type,rotate,smul_sub,sub_smul,Finset.sum_sub_distrib,smul_ite,ite_smul,smul_zero,zero_smul]
 congr 1
 · rw [Finset.sum_comm (f:=fun i j=>if b=i then c (i,j) • f (a,j) else 0),
       Finset.sum_comm (f:=fun i j=>if a=i then c (b,j) • f (i,j) else 0)]
   simp [Finset.sum_ite_eq']
 · simp [Finset.sum_ite_eq']
def col4{N:ℕ}(A B P Q:Mat N ℂ):ℂ:=trace (br A P*br B Q)
theorem invariant_col4{N:ℕ}(G A B P Q:Mat N ℂ):
 col4 (br G A) B P Q+col4 A (br G B) P Q+
 col4 A B (br G P) Q+col4 A B P (br G Q)=0:=by
 have J(X Y:Mat N ℂ):br (br G X) Y+br X (br G Y)=br G (br X Y):=by
  unfold br;noncomm_ring
 have D(X Y:Mat N ℂ):br G X*Y+X*br G Y=br G (X*Y):=by
  unfold br;noncomm_ring
 unfold col4
 rw [←Matrix.trace_add,←Matrix.trace_add,←Matrix.trace_add]
 have X:(br (br G A) P*br B Q+br A P*br (br G B) Q)+br A (br G P)*br B Q+br A P*br B (br G Q)=
   (br (br G A) P+br A (br G P))*br B Q+br A P*(br (br G B) Q+br B (br G Q)):=by
  rw [add_mul,mul_add];abel
 rw [X,J,J,D]
 unfold br
 rw [Matrix.trace_sub,Matrix.trace_mul_comm G _,sub_self]
lemma mul_units{N:ℕ}(i j k l:Fin N):(E (i,j):Mat N ℂ)*E (k,l)=if j=k then E (i,l) else 0:=by
 unfold E
 by_cases h:j=k
 · subst k;simp
 · rw [Matrix.single_mul_single_of_ne (1:ℂ) i j k h 1]
   simp [h]
lemma br_unit{N:ℕ}(a b:Fin N)(r:Ix N):br (E (a,b):Mat N ℂ) (E r)=rotate a b E r:=by
 rcases r with ⟨i,j⟩
 simp [br,rotate,mul_units,eq_comm]
lemma first_transfer{N:ℕ}(a b:Fin N)(r s p q:Ix N):
 rotate b a (fun x=>color x s p q) r=col4 (br (E (b,a)) (E r)) (E s) (E (d p)) (E (d q)):=by
 rw [br_unit];unfold rotate col4 color br
 split <;> split <;> simp [sub_mul,mul_sub,Matrix.trace_sub,mul_neg,neg_mul,Matrix.trace_neg,add_mul,mul_add,Matrix.trace_add] <;> ring
lemma second_transfer{N:ℕ}(a b:Fin N)(r s p q:Ix N):
 rotate b a (fun x=>color r x p q) s=col4 (E r) (br (E (b,a)) (E s)) (E (d p)) (E (d q)):=by
 rw [br_unit];unfold rotate col4 color br
 split <;> split <;> simp [sub_mul,mul_sub,Matrix.trace_sub,mul_neg,neg_mul,Matrix.trace_neg,add_mul,mul_add,Matrix.trace_add] <;> ring
lemma third_transfer{N:ℕ}(a b:Fin N)(r s p q:Ix N):
 -(rotate a b (fun x=>color r s x q) p)=col4 (E r) (E s) (br (E (b,a)) (E (d p))) (E (d q)):=by
 rw [br_unit];unfold rotate col4 color br d
 rcases p with ⟨i,j⟩
 dsimp
 by_cases h:b=i <;>by_cases k:a=j <;>
  simp [h,k,sub_mul,mul_sub,Matrix.trace_sub,mul_neg,neg_mul,Matrix.trace_neg,add_mul,mul_add,Matrix.trace_add] <;> ring
lemma fourth_transfer{N:ℕ}(a b:Fin N)(r s p q:Ix N):
 -(rotate a b (fun x=>color r s p x) q)=col4 (E r) (E s) (E (d p)) (br (E (b,a)) (E (d q))) :=by
 rw [br_unit];unfold rotate col4 color br d
 rcases q with ⟨i,j⟩
 dsimp
 by_cases h:b=i <;>by_cases k:a=j <;>
  simp [h,k,sub_mul,mul_sub,Matrix.trace_sub,mul_neg,neg_mul,Matrix.trace_neg,add_mul,mul_add,Matrix.trace_add] <;> ring
theorem actual_color_invariant{N:ℕ}(a b:Fin N)(r s p q:Ix N):
 rotate b a (fun x=>color x s p q) r+rotate b a (fun x=>color r x p q) s-
 rotate a b (fun x=>color r s x q) p-rotate a b (fun x=>color r s p x) q=0:=by
 rw [sub_eq_add_neg,sub_eq_add_neg,third_transfer,fourth_transfer,first_transfer,second_transfer]
 exact invariant_col4 _ _ _ _ _
#print axioms rotate_transfer
#print axioms actual_color_invariant
end AdS5CFT4.SUSY.FullMixed
