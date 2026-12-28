import AdS5CFT4.Protected.L5DoubleLinearMeasure
noncomputable section
namespace AdS5CFT4.Protected.L5Mixed
open Finset Matrix MvPolynomial
open AdS5CFT4.Protected.FiniteColorFtermLiteral (Pol Joint tag)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sub_left inner_sub_right)
open scoped Classical
abbrev Ix(N:ℕ):=Fin N×Fin N
abbrev AMat(N:ℕ):=Matrix (Fin N) (Fin N) (Pol (Ix N))
abbrev Full(N:ℕ):=Joint (Ix N)
variable {N:ℕ}
def liftAMat(P:AMat N):Matrix (Fin N) (Fin N) (Full N):=fun i j=>tag 0 (P i j)
def bLetter(N:ℕ):Matrix (Fin N) (Fin N) (Full N):=fun i j=>X (1,(i,j))
def cLetter(N:ℕ):Matrix (Fin N) (Fin N) (Full N):=fun i j=>X (2,(i,j))
def literalPQ(P Q:AMat N):Full N:=(cLetter N*liftAMat P*bLetter N*liftAMat Q).trace
def coeffPQ(P Q:AMat N)(e:Ix N×Ix N):Pol (Ix N):=P e.2.2 e.1.1*Q e.1.2 e.2.1
lemma pair_rotate{R α:Type*}[AddCommMonoid R][Fintype α](f:α→α→α→α→R):
 (∑i:α,∑j:α,∑k:α,∑l:α,f i j k l)=∑k:α,∑l:α,∑i:α,∑j:α,f i j k l:=by
 calc
  _=∑a:α×α,∑b:α×α,f a.1 a.2 b.1 b.2:=by simp only [Fintype.sum_prod_type]
  _=∑b:α×α,∑a:α×α,f a.1 a.2 b.1 b.2:=sum_comm
  _=_:=by simp only [Fintype.sum_prod_type]
lemma literalPQ_raw(P Q:AMat N):
 literalPQ P Q=∑i:Fin N,∑j:Fin N,∑k:Fin N,∑l:Fin N,
 (X (2,(i,j)):Full N)*(tag 0 (P j k)*(X (1,(k,l))*tag 0 (Q l i))):=by
 simp only [literalPQ,Matrix.mul_assoc,Matrix.trace,Matrix.diag,Matrix.mul_apply,liftAMat,bLetter,cLetter,mul_sum,sum_mul]
 apply sum_congr rfl;intro i _
 rw [sum_comm];apply sum_congr rfl;intro j _
 rw [sum_comm];apply sum_congr rfl;intro k _;apply sum_congr rfl;intro l _;ring
/-- Exact trace coefficient binding, no assumed cyclic matrix integral. -/
theorem actual_literal_packet(P Q:AMat N):literalPQ P Q=packet (coeffPQ P Q):=by
 rw [literalPQ_raw,pair_rotate]
 unfold packet
 simp only [Fintype.sum_prod_type,mark,coeffPQ,map_mul]
 apply sum_congr rfl;intro k _;apply sum_congr rfl;intro l _;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
def pairGram(P Q R S:AMat N):ℂ:=∑a:Ix N,∑b:Ix N,Gaussian.inner (P a.1 a.2*Q b.1 b.2) (R a.1 a.2*S b.1 b.2)
/-- Actual finite-color two marked contraction, all remaining A polynomials arbitrary. -/
theorem actual_literal_gram(P Q R S:AMat N):Gaussian.inner (literalPQ P Q) (literalPQ R S)=pairGram P Q R S:=by
 rw [actual_literal_packet,actual_literal_packet,actual_double_packet]
 let e:Ix N×Ix N≃Ix N×Ix N:=
  ⟨fun p=>((p.2.2,p.1.1),(p.1.2,p.2.1)),fun a=>((a.1.2,a.2.1),(a.2.2,a.1.1)),by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩;rfl,by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩;rfl⟩
 calc
  _=∑a:Ix N×Ix N,Gaussian.inner (P a.1.1 a.1.2*Q a.2.1 a.2.2) (R a.1.1 a.1.2*S a.2.1 a.2.2):=
   Equiv.sum_comp e (fun a=>Gaussian.inner (P a.1.1 a.1.2*Q a.2.1 a.2.2) (R a.1.1 a.1.2*S a.2.1 a.2.2))
  _=_:=by simp only [pairGram,Fintype.sum_prod_type]
lemma pairGram_swap(P Q R S:AMat N):pairGram Q P S R=pairGram P Q R S:=by
 unfold pairGram;rw [Finset.sum_comm]
 apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _
 rw [mul_comm (Q b.1 b.2),mul_comm (S b.1 b.2)]
def antisymPQ(P Q:AMat N):Full N:=literalPQ P Q-literalPQ Q P
/-- Two true reversal orientations, measured rather than a pairing ansatz. -/
theorem actual_antisym_gram(P Q R S:AMat N):Gaussian.inner (antisymPQ P Q) (antisymPQ R S)=2*(pairGram P Q R S-pairGram P Q S R):=by
 unfold antisymPQ
 simp only [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,actual_literal_gram]
 rw [pairGram_swap P Q S R,pairGram_swap P Q R S];ring
#print axioms actual_literal_packet
#print axioms actual_literal_gram
#print axioms actual_antisym_gram
end AdS5CFT4.Protected.L5Mixed
