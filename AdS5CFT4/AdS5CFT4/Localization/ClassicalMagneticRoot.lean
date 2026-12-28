import AdS5CFT4.Localization.SelectedMagneticPhase
import AdS5CFT4.Localization.OrientifoldHermiteParity
/-! The genuinely complex shifted classical Weyl determinants, not the
ordinary real Weyl measure with an inserted dual character. The root
lists are D: x_j ± x_i; B: these and x_i; C: these and 2x_i.
The odd/even Hermite identity holds over the full complex Cartan. -/
open Polynomial Finset Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.ClassicalMagnetic
open SelectedMagnetic MagneticHermite OrientifoldHermiteParity
def pairC{N:ℕ}(a:Fin N→ℂ):ℂ:=
  ∏i:Fin N,∏j∈Ioi i,(a j-a i)*(a j+a i)
def rootCplx{N:ℕ}(e:ℕ)(a:Fin N→ℂ):ℂ:=
  (∏i,a i^e)*pairC a
theorem pair_det{N:ℕ}(a:Fin N→ℂ):
    pairC a=(Matrix.vandermonde (fun i↦(a i)^2)).det:=by
  rw [Matrix.det_vandermonde]
  unfold pairC
  apply prod_congr rfl;intro i _
  apply prod_congr rfl;intro j _;ring
lemma parity_poly_identity(e n:ℕ)(E:e≤1):
    hermiteR (occupation e n)=X^e*(parityPoly e n).comp (X^2):=by
  apply Polynomial.funext
  intro x
  simpa [occupation,eval_mul,eval_pow,eval_comp] using hermite_reassembled e n E x
lemma parity_complex(e n:ℕ)(E:e≤1)(a:ℂ):
    (H (occupation e n)).eval a=a^e*((parityPoly e n).map Complex.ofRealHom).eval (a^2):=by
  have P:=congrArg (Polynomial.map Complex.ofRealHom) (parity_poly_identity e n E)
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_comp] at P
  unfold H
  rw [P,eval_mul,eval_pow,eval_comp,eval_pow,eval_X]
theorem shifted_root{N:ℕ}(e:ℕ)(E:e≤1)(B:cartan N)(z:ℂ)(x:cartan N):
    A (fun j:Fin N↦occupation e j) B z x=rootCplx e (fun i↦(x i:ℂ)+z*(B i:ℂ)):=by
  let a:Fin N→ℂ:=fun i↦(x i:ℂ)+z*(B i:ℂ)
  have M:slaterC (fun j:Fin N↦occupation e j) B z x=
      Matrix.diagonal (fun i↦a i^e)*Matrix.of (fun i j:Fin N↦
        ((parityPoly e j).map Complex.ofRealHom).eval ((a i)^2)):=by
    ext i j
    rw [Matrix.diagonal_mul]
    exact parity_complex e j E (a i)
  unfold A
  rw [M,Matrix.det_mul,Matrix.det_diagonal]
  change _=rootCplx e a
  rw [rootCplx,pair_det,←Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i↦(a i)^2)
    (fun j↦(parityPoly e j).map Complex.ofRealHom)
    (fun j↦((parityMonic e j).natDegree_map Complex.ofRealHom).trans (parityDegree e j))
    (fun j↦(parityMonic e j).map _)]
theorem C_factor{N:ℕ}(a:Fin N→ℂ):
    pairC a*(∏i,2*a i)=2^N*rootCplx 1 a:=by
  simp [rootCplx,prod_mul_distrib];ring
#print axioms parity_complex
#print axioms shifted_root
#print axioms C_factor
end AdS5CFT4.Localization.ClassicalMagnetic
