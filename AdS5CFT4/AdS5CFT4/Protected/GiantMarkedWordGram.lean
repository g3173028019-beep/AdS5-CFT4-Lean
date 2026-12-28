import AdS5CFT4.Protected.GiantCofactorGram
import AdS5CFT4.Perturbative.GiantOpenColor

/-! Genuine one-mark maximal determinant operator for a word formed
only from independent Gaussian flavors. The brane field Z and the
word field Y are integrated over their full ordered entries. The
covariance is exact at finite rank, without planar contraction or
a Gaussian-independence assumption about individual cofactors. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor
open Matrix Finset MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
variable {N:ℕ}

abbrev Entries(N:ℕ):=Exterior.Edge N→ℂ
abbrev Word(N:ℕ):=Matrix (I N) (I N) (P N)
def actualMatrix(x:Entries N):Matrix (I N) (I N) ℂ:=Matrix.of (fun i j=>x (i,j))
def readWord(W:Word N)(y:Entries N):Matrix (I N) (I N) ℂ:=W.map (eval y)
def productLaw(N:ℕ):Measure (Entries N×Entries N):=(Gaussian.ensemble (Exterior.Edge N)).prod (Gaussian.ensemble (Exterior.Edge N))

def marked(W:Word N)(z:Entries N×Entries N):ℂ:=
 ∑e:Exterior.Edge N,eval z.1 (cofactor e.1 e.2)*eval z.2 (W e.1 e.2)

lemma actual_cofactor_eval(a b:I N)(x:Entries N):
 eval x (cofactor a b)=((actualMatrix x).updateRow a (Pi.single b 1)).det:=by
 unfold cofactor
 rw [RingHom.map_det]
 congr 1
 ext i j
 change eval x ((Exterior.entries N).updateRow a (Pi.single b 1) i j)=((actualMatrix x).updateRow a (Pi.single b 1)) i j
 simp only [updateRow_apply]
 split_ifs with E
 · by_cases H:j=b <;>simp [Pi.single_apply,H]
 · simp [actualMatrix,Exterior.entries]

theorem physical_marked(W:Word N)(z:Entries N×Entries N):
 marked W z=AdS5CFT4.Perturbative.GiantOpen.marked (actualMatrix z.1) (readWord W z.2):=by
 rw [AdS5CFT4.Perturbative.GiantOpen.actual_cofactor,marked,Fintype.sum_prod_type]
 simp_rw [actual_cofactor_eval,readWord,Matrix.map_apply]
 rw [Finset.sum_comm]

def jointInner(W V:Word N):ℂ:=∫z,conj (marked W z)*marked V z ∂productLaw N

def summand(W V:Word N)(e f:Exterior.Edge N)(z:Entries N×Entries N):ℂ:=
 (conj (eval z.1 (cofactor e.1 e.2))*eval z.1 (cofactor f.1 f.2))*
 (conj (eval z.2 (W e.1 e.2))*eval z.2 (V f.1 f.2))

lemma measured_expand(W V:Word N)(z:Entries N×Entries N):
 conj (marked W z)*marked V z=∑e:Exterior.Edge N,∑f:Exterior.Edge N,summand W V e f z:=by
 unfold marked summand
 rw [map_sum,sum_mul]
 simp_rw [mul_sum,map_mul]
 apply sum_congr rfl
 intro e _
 apply sum_congr rfl
 intro f _
 ring

set_option maxHeartbeats 600000 in
lemma summand_integrable(W V:Word N)(e f:Exterior.Edge N):Integrable (summand W V e f) (productLaw N):=by
 unfold summand productLaw
 exact (Gaussian.integrable_pair (cofactor e.1 e.2) (cofactor f.1 f.2)).mul_prod
  (Gaussian.integrable_pair (W e.1 e.2) (V f.1 f.2))

set_option maxHeartbeats 400000 in
lemma summand_integral(W V:Word N)(e f:Exterior.Edge N):
 (∫z,summand W V e f z ∂productLaw N)=
 Gaussian.inner (cofactor e.1 e.2) (cofactor f.1 f.2)*Gaussian.inner (W e.1 e.2) (V f.1 f.2):=by
 unfold summand productLaw Gaussian.inner
 exact integral_prod_mul (μ:=Gaussian.ensemble (Exterior.Edge N)) (ν:=Gaussian.ensemble (Exterior.Edge N))
  (fun x:Entries N=>conj (eval x (cofactor e.1 e.2))*eval x (cofactor f.1 f.2))
  (fun y:Entries N=>conj (eval y (W e.1 e.2))*eval y (V f.1 f.2))

set_option maxHeartbeats 600000 in
theorem whole_marked_inner(n:ℕ)(W V:Word (n+1)):
 jointInner W V=(n.factorial:ℂ)*∑e:Exterior.Edge (n+1),Gaussian.inner (W e.1 e.2) (V e.1 e.2):=by
 unfold jointInner
 simp_rw [measured_expand]
 rw [integral_finsetSum _ (fun e _=>integrable_finsetSum _ (fun f _=>summand_integrable W V e f))]
 simp_rw [integral_finsetSum _ (fun f _=>summand_integrable W V _ f),summand_integral,cofactor_covariance]
 rw [mul_sum]
 apply sum_congr rfl
 intro e _
 rw [sum_eq_single e]
 · simp
 · intro f _ H
   have E:¬(e.1=f.1 ∧ e.2=f.2):=fun K=>H (Prod.ext K.1.symm K.2.symm)
   simp [E]
 · simp

/-- The true Hilbert-Schmidt word trace with the original full
single-flavor Gaussian matrix. -/
theorem read_trace(W V:Word N)(y:Entries N):
 ((readWord W y).conjTranspose*readWord V y).trace=
 ∑e:Exterior.Edge N,conj (eval y (W e.1 e.2))*eval y (V e.1 e.2):=by
 rw [Fintype.sum_prod_type]
 simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,readWord,Matrix.map_apply]
 rw [Finset.sum_comm]
 rfl

theorem actual_independent_word_gram(n:ℕ)(W V:Word (n+1)):
 jointInner W V=(n.factorial:ℂ)*(∫y,((readWord W y).conjTranspose*readWord V y).trace ∂Gaussian.ensemble (Exterior.Edge (n+1))):=by
 rw [whole_marked_inner]
 congr 1
 simp_rw [read_trace]
 rw [integral_finsetSum _ (fun e _=>Gaussian.integrable_pair (W e.1 e.2) (V e.1 e.2))]
 rfl

#print axioms physical_marked
#print axioms whole_marked_inner
#print axioms actual_independent_word_gram
end AdS5CFT4.Protected.GiantCofactor
