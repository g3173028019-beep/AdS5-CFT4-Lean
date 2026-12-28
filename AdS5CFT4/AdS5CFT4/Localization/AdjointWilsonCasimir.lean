import AdS5CFT4.Localization.AdjointWilsonMatrix
/-! # Independent actual adjoint Lie-algebra Casimir
In the complexified matrix algebra (real coefficient form
suffices for this identity), apply the literal commutator by
each matrix unit. The original double-adjoint sum on an arbitrary
matrix equals 2N X−2 Tr(X) I. Its tracefree part therefore
has conventional quadratic Casimir N with fundamental trace
normalization 1/2. The central matrix unit combination acts
trivially, unlike a fundamental or symmetric representation.
-/
open Matrix Finset
namespace AdS5CFT4.Localization.AdjointWilsonCasimir
open AdjointWilsonMatrix
variable (N:ℕ) [NeZero N]

def ad(i j:Fin N)(X:Mat N):Mat N:=E N i j*X-X*E N i j

theorem left(i j a b:Fin N)(X:Mat N):
    (E N i j*X) a b=if a=i then X j b else 0:=by
  unfold E
  by_cases H:a=i <;> simp [Matrix.mul_apply,Matrix.single_apply,eq_comm (a:=i),H]

theorem right(i j a b:Fin N)(X:Mat N):
    (X*E N i j) a b=if b=j then X a i else 0:=by
  unfold E
  by_cases H:b=j <;> simp [Matrix.mul_apply,Matrix.single_apply,eq_comm (a:=j),H]

theorem entry(i j a b:Fin N)(X:Mat N):
    ad N i j X a b=(if a=i then X j b else 0)-(if b=j then X a i else 0):=by
  unfold ad
  rw [Matrix.sub_apply,left,right]

theorem square_entry(i j a b:Fin N)(X:Mat N):
    ad N i j (ad N j i X) a b=
      (if a=i then X i b else 0)+(if b=j then X a j else 0)-
      (if a=i ∧ b=i then X j j else 0)-
      (if a=j ∧ b=j then X i i else 0):=by
  rw [entry,entry,entry]
  by_cases I:i=j <;> by_cases H:a=i <;> by_cases K:b=j <;> by_cases L:b=i <;> by_cases M:a=j <;> simp [H,K,L,M,I,eq_comm (a:=j)] <;> ring

def sumAd(X:Mat N):Mat N:=∑i:Fin N,∑j:Fin N,ad N i j (ad N j i X)

theorem selected_trace(X:Mat N)(a b:Fin N):
    (∑i:Fin N,∑j:Fin N,if a=i ∧ b=i then X j j else 0)=if a=b then X.trace else 0:=by
  by_cases H:a=b
  · subst b
    simp [Matrix.trace,eq_comm (a:=a)]
  · have Q(i:Fin N):¬(a=i ∧ b=i):=fun h ↦H (h.1.trans h.2.symm)
    simp [Q,H]

theorem exact_sum(X:Mat N):sumAd N X=(2*(N:ℝ)) • X-(2*X.trace) • (1:Mat N):=by
  ext a b
  unfold sumAd
  simp only [Matrix.sum_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,square_entry,
    sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,selected_trace]
  have S:(∑i:Fin N,∑j:Fin N,if a=j ∧ b=j then X i i else 0)=if a=b then X.trace else 0:=by
    rw [Finset.sum_comm,selected_trace]
  rw [S]
  by_cases H:a=b <;> simp [H,Matrix.one_apply] <;> ring

theorem casimir(X:Mat N)(T:X.trace=0):
    (1/2:ℝ) • sumAd N X=(N:ℝ) • X:=by
  rw [exact_sum,T]
  simp [smul_smul]

#print axioms exact_sum
#print axioms casimir
end AdS5CFT4.Localization.AdjointWilsonCasimir
