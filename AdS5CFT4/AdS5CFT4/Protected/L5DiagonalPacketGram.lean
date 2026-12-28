import AdS5CFT4.Protected.L5LiteralSpectator
noncomputable section
namespace AdS5CFT4.Protected.L5Mixed
open Finset MvPolynomial Matrix
open AdS5CFT4.Protected.FiniteColorFtermLiteral (Pol)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right inner_conj)
open scoped Classical ComplexConjugate
variable {N:ℕ}
lemma diag_sieve{R:Type*}[AddCommMonoid R](f:Ix N→R):
 (∑a:Ix N,if a.1=a.2 then f a else 0)=∑i:Fin N,f (i,i):=by
 rw [Fintype.sum_prod_type]
 apply sum_congr rfl;intro i _
 rw [sum_eq_single i]
 · simp
 · intro j _ h;simp [Ne.symm h]
 · simp
/-- Actual Gaussian index closure against one identity matrix, retaining its scalar multiplier. -/
theorem pairGram_first_diag(p:Pol (Ix N))(Q R S:AMat N):
 pairGram (p•(1:AMat N)) Q R S=∑b:Ix N,Gaussian.inner (p*Q b.1 b.2) (R.trace*S b.1 b.2):=by
 unfold pairGram;rw [Finset.sum_comm]
 apply sum_congr rfl;intro b _
 have E(a:Ix N):Gaussian.inner ((p•(1:AMat N)) a.1 a.2*Q b.1 b.2) (R a.1 a.2*S b.1 b.2)=
  if a.1=a.2 then Gaussian.inner (p*Q b.1 b.2) (R a.1 a.2*S b.1 b.2) else 0:=by
  by_cases h:a.1=a.2
  · simp [h,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  · simp [h,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Gaussian.inner_coeff]
 simp_rw [E];rw [diag_sieve,←inner_sum_right]
 have T:(∑i:Fin N,R i i*S b.1 b.2)=R.trace*S b.1 b.2:=by simp [Matrix.trace,Matrix.diag,sum_mul]
 rw [T]
lemma pairGram_conj(P Q R S:AMat N):conj (pairGram P Q R S)=pairGram R S P Q:=by
 unfold pairGram;simp only [map_sum,inner_conj]
theorem pairGram_right_diag(p:Pol (Ix N))(P Q S:AMat N):
 pairGram P Q (p•(1:AMat N)) S=∑b:Ix N,Gaussian.inner (P.trace*Q b.1 b.2) (p*S b.1 b.2):=by
 rw [←pairGram_conj (p•(1:AMat N)) S P Q,pairGram_first_diag]
 simp only [map_sum,inner_conj]
/-- Opposite marked identity slots close to the genuine product of the two remaining traces. -/
theorem pairGram_opposite_diag(p r:Pol (Ix N))(Q R:AMat N):
 pairGram (p•(1:AMat N)) Q R (r•(1:AMat N))=Gaussian.inner (p*Q.trace) (R.trace*r):=by
 rw [pairGram_first_diag]
 have E(b:Ix N):Gaussian.inner (p*Q b.1 b.2) (R.trace*(r•(1:AMat N)) b.1 b.2)=
  if b.1=b.2 then Gaussian.inner (p*Q b.1 b.2) (R.trace*r) else 0:=by
  by_cases h:b.1=b.2
  · simp [h,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  · simp [h,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Gaussian.inner_coeff]
 simp_rw [E];rw [diag_sieve,←inner_sum_left]
 have T:(∑i:Fin N,p*Q i i)=p*Q.trace:=by simp [Matrix.trace,Matrix.diag,mul_sum]
 rw [T]
#print axioms pairGram_first_diag
#print axioms pairGram_right_diag
#print axioms pairGram_opposite_diag
end AdS5CFT4.Protected.L5Mixed
