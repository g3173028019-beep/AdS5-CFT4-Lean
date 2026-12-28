import AdS5CFT4.Protected.HolomorphicInvariantTraceRing

/-! Real compact color conjugation on the original single-adjoint
holomorphic Cartesian Gaussian polynomial algebra. The explicit
U⊗conj(U) rows are unitary, so this is an actual measured isometry
with true inverse U†, preserving homogeneous degree. The fixed
polynomials are exactly the earlier physically defined conjugation
invariants. The compact action is not inferred just from characters
or diagonal spectral data. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (Mat readMatrix)
open AdS5CFT4.Protected.WickReal.Frame (lift lift_X creation pairing orthogonal measured_isometry)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def compactU(U:Mat N):Prop:=U*Uᴴ=1∧Uᴴ*U=1
def colorRows(U:Mat N)(e f:Fin N×Fin N):ℂ:=U e.1 f.1*conj (U e.2 f.2)
def conjugateGauge(U:Mat N):P N→ₐ[ℂ]P N:=lift (colorRows U)

lemma compact_row(U:Mat N)(h:compactU U)(i k:Fin N):
 (∑j:Fin N,conj (U i j)*U k j)=if i=k then 1 else 0:=by
 have E:=congrArg (fun A:Mat N=>A k i) h.1
 simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm,mul_comm] using E

lemma color_orthogonal(U:Mat N)(h:compactU U):orthogonal (colorRows U):=by
 intro e f
 rcases e with ⟨i,j⟩;rcases f with ⟨k,l⟩
 unfold pairing colorRows
 rw [Fintype.sum_prod_type]
 have E(r s:Fin N):conj (U i r*conj (U j s))*(U k r*conj (U l s))=
  (conj (U i r)*U k r)*(U j s*conj (U l s)):=by simp [map_mul];ring
 simp_rw [E,←mul_sum]
 rw [←sum_mul,compact_row U h i k]
 have H:(∑s:Fin N,U j s*conj (U l s))=if j=l then 1 else 0:=by
  simpa [mul_comm,eq_comm] using compact_row U h l j
 rw [H]
 by_cases A:i=k <;>by_cases B:j=l <;>simp [A,B,eq_comm]

theorem true_conjugation_isometry(U:Mat N)(h:compactU U)(F G:P N):
 Gaussian.inner (conjugateGauge U F) (conjugateGauge U G)=Gaussian.inner F G:=
 measured_isometry _ (color_orthogonal U h) _ _

def matrixOf(z:Fin N×Fin N→ℂ):Mat N:=fun i j=>z (i,j)
lemma coord_matrix_inverse(z:Fin N×Fin N→ℂ):readMatrix (matrixOf z)=z:=by funext e;rcases e with ⟨i,j⟩;rfl
lemma matrix_coord_inverse(A:Mat N):matrixOf (readMatrix A)=A:=by apply Matrix.ext;intro i j;rfl

lemma eval_gauge_X(U:Mat N)(z:Fin N×Fin N→ℂ)(i j:Fin N):
 eval z (conjugateGauge U (X (i,j)))=(U*matrixOf z*Uᴴ) i j:=by
 rw [conjugateGauge,lift_X,creation]
 simp only [map_sum,map_mul,eval_C,eval_X,Fintype.sum_prod_type,colorRows,Matrix.mul_apply,Matrix.conjTranspose_apply,matrixOf,Finset.sum_mul]
 rw [sum_comm]
 apply sum_congr rfl;intro s hs
 apply sum_congr rfl;intro r hr
 change U i r*conj (U j s)*z (r,s)=U i r*z (r,s)*conj (U j s)
 ring

theorem eval_conjugateGauge(U:Mat N)(z:Fin N×Fin N→ℂ)(F:P N):
 eval z (conjugateGauge U F)=eval (readMatrix (U*matrixOf z*Uᴴ)) F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [conjugateGauge,lift]
 | add p q hp hq=>simp [map_add,hp,hq]
 | mul_X p e hp=>
  rw [map_mul,map_mul,hp,map_mul,eval_X]
  rcases e with ⟨i,j⟩
  rw [eval_gauge_X,readMatrix]

lemma eval_conjugate_matrix(U A:Mat N)(F:P N):
 eval (readMatrix A) (conjugateGauge U F)=eval (readMatrix (U*A*Uᴴ)) F:=by
 rw [eval_conjugateGauge,matrix_coord_inverse]

theorem homogeneous_conjugateGauge{d:ℕ}(U:Mat N)(F:P N)(hd:F.IsHomogeneous d):
 (conjugateGauge U F).IsHomogeneous d:=by
 have E:=hd.eval₂ C (creation ∘ colorRows U) (fun r=>isHomogeneous_C _ _) (n:=1) (fun e=>by
   unfold Function.comp creation
   exact IsHomogeneous.sum _ _ _ (fun f _=>isHomogeneous_C_mul_X _ _))
 simpa [conjugateGauge,lift,aeval_def,Function.comp_def] using E

theorem compactU_inv(U:Mat N)(h:compactU U):compactU Uᴴ:=by
 exact ⟨by simpa using h.2,by simpa using h.1⟩

theorem gauge_inverse(U:Mat N)(h:compactU U)(F:P N):
 conjugateGauge U (conjugateGauge Uᴴ F)=F:=by
 apply MvPolynomial.funext;intro z
 rw [←coord_matrix_inverse z,eval_conjugate_matrix,eval_conjugate_matrix,conjTranspose_conjTranspose]
 have E:Uᴴ*(U*matrixOf z*Uᴴ)*U=matrixOf z:=by
   rw [←Matrix.mul_assoc,←Matrix.mul_assoc,h.2,one_mul,Matrix.mul_assoc,h.2,mul_one]
 rw [E]

theorem invariant_fixed(F:P N):invariantU F↔∀U:Mat N,compactU U→conjugateGauge U F=F:=by
 constructor
 · intro h U hU
   apply MvPolynomial.funext;intro z
   rw [eval_conjugateGauge,←coord_matrix_inverse z]
   exact h U hU.1 hU.2 (matrixOf z)
 · intro h U h1 h2 A
   rw [←eval_conjugate_matrix,h U ⟨h1,h2⟩]

#print axioms true_conjugation_isometry
#print axioms invariant_fixed
end AdS5CFT4.Protected.SingleParticle
