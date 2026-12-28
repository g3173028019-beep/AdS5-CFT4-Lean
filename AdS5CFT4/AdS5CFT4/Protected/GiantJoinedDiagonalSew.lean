import AdS5CFT4.Protected.GiantAdjugateMatrixDerivative
import AdS5CFT4.Protected.SO6SingletWitnessUnits
/-! True original matrix evaluations of a determinant word in a
diagonal heavy matrix and a single off-diagonal light pair. The
adjugate evaluation follows from ZA=detZ I and nonzero diagonal
entries, not an assumed inverse formula for its original derivative. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative
open AdS5CFT4.Protected.SixSinglet (sPair pPair sPair_square pPair_trace)
open AdS5CFT4.Perturbative.SO6 (unit)
open scoped Classical
abbrev EvalMat(N:ℕ):=Matrix (Fin N) (Fin N) ℂ

def diagonalEval{N:ℕ}(z:Fin N→ℂ)(a b:Fin N):P N→+*ℂ:=
 eval (fun e=>if e.1 then (diagonal z:EvalMat N) e.2.1 e.2.2 else sPair a b e.2.1 e.2.2)
def diagDet{N:ℕ}(z:Fin N→ℂ):ℂ:=∏i:Fin N,z i
def diagInvSum{N:ℕ}(z:Fin N→ℂ):ℂ:=∑i:Fin N,(z i)⁻¹

lemma diagonal_eval_Z{N:ℕ}(z:Fin N→ℂ)(a b:Fin N):
 (diagonalEval z a b).mapMatrix (Zmat N)=diagonal z:=by
 apply Matrix.ext
 intro i j
 simp [diagonalEval,Zmat,letter]
lemma diagonal_eval_X{N:ℕ}(z:Fin N→ℂ)(a b:Fin N):
 (diagonalEval z a b).mapMatrix (Xmat N)=sPair a b:=by
 apply Matrix.ext
 intro i j
 simp [diagonalEval,Xmat,letter]
lemma diagonal_eval_det{N:ℕ}(z:Fin N→ℂ)(a b:Fin N):
 diagonalEval z a b (giant N)=diagDet z:=by
 rw [giant,RingHom.map_det,diagonal_eval_Z,det_diagonal];rfl
lemma diagonal_det_nonzero{N:ℕ}(z:Fin N→ℂ)(h:∀i,z i≠0):diagDet z≠0:=by
 exact Finset.prod_ne_zero_iff.mpr (fun i _=>h i)

theorem diagonal_eval_adj{N:ℕ}(z:Fin N→ℂ)(a b:Fin N)(h:∀i,z i≠0):
 (diagonalEval z a b).mapMatrix (adj N)=diagonal (fun i=>diagDet z*(z i)⁻¹):=by
 let φ:=diagonalEval z a b
 have H:Zmat N*adj N=giant N•(1:GM N):=Matrix.mul_adjugate _
 have E:=congrArg φ.mapMatrix H
 have S:φ.mapMatrix (giant N•(1:GM N))=diagDet z•(1:EvalMat N):=by
   apply Matrix.ext
   intro i j
   change φ (giant N*(1:GM N) i j)=_
   rw [map_mul]
   change diagonalEval z a b (giant N)*φ ((1:GM N) i j)=_
   rw [diagonal_eval_det]
   by_cases H:i=j <;>simp [H,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
 rw [map_mul,show φ.mapMatrix (Zmat N)=diagonal z from diagonal_eval_Z z a b,S] at E
 apply Matrix.ext
 intro i j
 have U:=congrArg (fun M:EvalMat N=>M i j) E
 rw [Matrix.diagonal_mul] at U
 simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.diagonal_apply] at U ⊢
 change φ.mapMatrix (adj N) i j=_
 by_cases J:i=j
 · subst j
   simp only [ite_true,mul_one] at U ⊢
   apply (eq_mul_inv_iff_mul_eq₀ (h i)).mpr
   simpa only [mul_comm] using U
 · simp only [J,ite_false,mul_zero] at U ⊢
   exact (mul_eq_zero.mp U).resolve_left (h i)

lemma diagonal_adj_trace{N:ℕ}(z:Fin N→ℂ)(a b:Fin N)(h:∀i,z i≠0):
 diagonalEval z a b (adj N).trace=diagDet z*diagInvSum z:=by
 rw [AddMonoidHom.map_trace]
 change ((diagonalEval z a b).mapMatrix (adj N)).trace=_
 rw [diagonal_eval_adj z a b h,Matrix.trace_diagonal]
 unfold diagInvSum
 rw [Finset.mul_sum]

lemma unit_left_diag{N:ℕ}(z:Fin N→ℂ)(a b:Fin N):
 diagonal z*(unit a b:EvalMat N)=z a•unit a b:=by
 apply Matrix.ext
 intro i j
 rw [Matrix.diagonal_mul]
 by_cases H:a=i <;>by_cases K:b=j <;>simp [unit,Matrix.single_apply,H,K,Matrix.smul_apply,smul_eq_mul]
lemma unit_right_diag{N:ℕ}(z:Fin N→ℂ)(a b:Fin N):
 (unit a b:EvalMat N)*diagonal z=z b•unit a b:=by
 apply Matrix.ext
 intro i j
 rw [Matrix.mul_diagonal]
 by_cases H:a=i <;>by_cases K:b=j <;>simp [unit,Matrix.single_apply,H,K,Matrix.smul_apply,smul_eq_mul]

theorem two_diag_pair_trace{N:ℕ}(z w:Fin N→ℂ)(a b:Fin N)(H:a≠b):
 (diagonal z*sPair a b*diagonal w*sPair a b).trace=z a*w b+z b*w a:=by
 simp only [sPair,mul_add,add_mul,Matrix.trace_add,unit_left_diag,
   Matrix.smul_mul,Matrix.mul_smul,unit_right_diag,
   AdS5CFT4.Protected.SixSinglet.color_unit_prod,H,H.symm,ite_true,ite_false,
   smul_zero,Matrix.trace_zero,zero_add,add_zero,Matrix.trace_smul,smul_eq_mul,
   AdS5CFT4.Protected.SixSinglet.color_unit_trace,mul_one]
 ring

#print axioms diagonal_eval_adj
#print axioms two_diag_pair_trace
end AdS5CFT4.Protected.GiantLoop
