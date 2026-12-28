import AdS5CFT4.Perturbative.HelicalPolarizedRow
import AdS5CFT4.Perturbative.CoherentHelixPolynomial
import Mathlib.Algebra.Polynomial.Roots
/-! # Explicit coefficient formula for every finite fixed-spin matrix element

After both physical word sums, all lengths follow from the trace/determinant
recurrence of the *computed* auxiliary row. The source polynomial depends on
y=r², not r. No saddle-point treatment of the central coefficient is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HelicalTransfer
open Complex Matrix XXX CircularString CircularCurve MagnonRep Polynomial
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
def recur {R:Type*} [CommRing R] (t p:R):ℕ→R
  | 0=>2
  | 1=>t
  | n+2=>t*recur t p (n+1)-p*recur t p n
theorem recur_eval (t p:Polynomial ℂ) (n:ℕ) (x:ℂ):
    (recur t p n).eval x=recur (t.eval x) (p.eval x) n:=by
  induction n using Nat.twoStepInduction with
  | zero=>simp [recur]
  | one=>rfl
  | more n I J=>simp [recur,I,J]
theorem recurrence (B:HMat) (n:ℕ):(B^n).trace=recur B.trace B.det n:=by
  induction n using Nat.twoStepInduction with
  | zero=>norm_num [recur,Matrix.trace,Fin.sum_univ_two]
  | one=>simp [recur]
  | more n U V=>
    rw [pow_add B n 2,cayley,Matrix.mul_sub,mul_smul_comm,mul_smul_comm,Matrix.mul_one,
      ←pow_succ,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,U,V];rfl
def headP (u:ℂ) (d:ℝ):Polynomial ℂ:=
  C (phase (-d)/2)*(C u*(1+Polynomial.X)+1)+C (phase d/2)*(C u*(1+Polynomial.X)+Polynomial.X)
def detP (u:ℂ):Polynomial ℂ:=C (u*(u+1)/4)*(1+Polynomial.X)^2
theorem read (u r:ℂ) (d:ℝ):
    (K u r*rot (-d)).trace=(headP u d).eval (r^2) ∧
    (K u r*rot (-d)).det=(detP u).eval (r^2):=by
  constructor
  · simp [K,rot,headP,Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply];ring
  · rw [Matrix.det_mul,show (rot (-d)).det=1 by simpa [rot,Matrix.det_fin_two] using phase_inv d,mul_one]
    simp [K,detP,Matrix.det_fin_two];ring
theorem entire_polynomial (u:ℂ) (n:ℕ) (N:n≠0) (m:ℤ):
    let d:=2*Real.pi*m/n
    src (seq d) u 0 n=recur (headP u d) (detP u) n:=by
  dsimp only;let d:ℝ:=2*Real.pi*m/n
  apply Polynomial.eq_of_infinite_eval_eq;apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℂ))).mono
  rintro _ ⟨k,rfl⟩;let r:=Real.sqrt (k:ℝ)
  have Q:(r:ℂ)^2=(k:ℂ):=by dsimp [r];rw [←Complex.ofReal_pow,Real.sq_sqrt (by positivity)];rfl
  change (src (seq d) u 0 n).eval (k:ℂ)=(recur (headP u d) (detP u) n).eval (k:ℂ)
  rw [←Q,physical_source u r n N m,recurrence,recur_eval,(read u (r:ℂ) d).1,(read u (r:ℂ) d).2]
theorem normalized (u:ℂ) (n k:ℕ) (N:n≠0) (m:ℤ):
    let d:=2*Real.pi*m/n
    projected (seq d) u 0 n k/
      (∑x:Row n,if number n x=k then conj (amplitude (seq d) 0 n x)*amplitude (seq d) 0 n x else 0)=
    (recur (headP u d) (detP u) n).coeff k/((n.choose k:ℂ)*(1/2:ℂ)^n):=by
  dsimp only;rw [←coefficient,entire_polynomial u n N m,norm_projection]
end AdS5CFT4.Perturbative.HelicalTransfer
#print axioms AdS5CFT4.Perturbative.HelicalTransfer.normalized
