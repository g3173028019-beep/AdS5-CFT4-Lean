import AdS4CFT3.D4FluxActualSchurQuotient
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Actual Schur specialization at a zero eigenvalue. We need this
to compute the truly finite-N root-of-unity probe on all Young
states, including N>charge. The proof is literal determinant
expansion and polynomial cancellation, so the coincident zero
eigenvalues require no dividing by a zero Vandermonde. -/
noncomputable section
namespace AdS5CFT4.Protected.SPOExact
open Matrix Finset MvPolynomial
open AdS4CFT3.D4FluxActualSchurQuotient (numerator sea schur bialternant schur_unique sea_ne)
open scoped Classical

abbrev P(n:ℕ):=MvPolynomial (Fin n) ℂ
def drop0(n:ℕ):P (n+1)→ₐ[ℂ]P n:=aeval (Fin.cases 0 X)
def tailProfile {n:ℕ}(u:Fin (n+1)→ℕ):Fin n→ℕ:=fun i=>u i.succ-1

lemma drop_X0(n:ℕ):drop0 n (X (0:Fin (n+1)))=0:=by simp [drop0]
lemma drop_Xsucc(n:ℕ)(i:Fin n):drop0 n (X i.succ)=X i:=by simp [drop0]

/-- The leading zero eigenvalue removes the first occupied row when
that actual occupation is zero. All remaining columns supply the
same one-power product to the numerator and vacuum denominator. -/
theorem drop_numerator {n:ℕ}(u:Fin (n+1)→ℕ)(hu:StrictMono u)(h0:u 0=0):
 drop0 n (numerator u)=(∏j:Fin n,(X j:P n))*numerator (tailProfile u):=by
 unfold numerator
 rw [AlgHom.map_det]
 let A:Matrix (Fin (n+1)) (Fin (n+1)) (P n):=
   (drop0 n).mapMatrix (Matrix.of fun i j=>(X j:P (n+1))^u i)
 change A.det=_
 have A0:A 0 0=1:=by simp [A,h0]
 have Arest(i:Fin (n+1))(hi:i≠0):A i 0=0:=by
    have P:0<u i:=by
      have H : (0 : Fin (n+1)) < i :=Fin.pos_iff_ne_zero.mpr hi
      simpa [h0] using hu H
    simp [A,drop_X0,zero_pow P.ne']
 have minor: A.submatrix Fin.succ Fin.succ =
    (Matrix.of fun i j:Fin n=>(X j:P n)^tailProfile u i)*Matrix.diagonal (fun j:Fin n=>(X j:P n)):=by
   ext i j
   have P:0<u i.succ:=by simpa [h0] using hu (Fin.succ_pos i)
   simp only [Matrix.submatrix_apply, A,AlgHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,map_pow,drop_Xsucc,Matrix.mul_diagonal]
   unfold tailProfile
   rw [←pow_succ,show u i.succ-1+1=u i.succ by omega]
 rw [Matrix.det_succ_column_zero,Finset.sum_eq_single 0]
 · simp only [A0,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,minor,Matrix.det_mul,Matrix.det_diagonal]
   ring
 · intro i _ hi
   simp [Arest i hi]
 · simp

lemma drop_sea(n:ℕ):drop0 n (sea (n+1))=(∏j:Fin n,(X j:P n))*sea n:=by
 unfold sea
 rw [drop_numerator (fun i:Fin (n+1)=>i.val) (fun _ _ h=>h) rfl]
 congr 1

theorem actual_zero_stability {n:ℕ}(u:Fin (n+1)→ℕ)(hu:StrictMono u)(h0:u 0=0):
 drop0 n (schur u)=schur (tailProfile u):=by
 have H:=congrArg (drop0 n) (bialternant u)
 rw [map_mul,drop_sea,drop_numerator u hu h0,mul_assoc] at H
 have Z:(∏j:Fin n,(X j:P n))≠0:=prod_ne_zero_iff.mpr (fun j _=>X_ne_zero _)
 exact schur_unique _ _ (mul_left_cancel₀ Z H)

lemma eval_drop0 {n:ℕ}(z:Fin n→ℂ)(F:P (n+1)):
 eval (Fin.cases 0 z) F=eval z (drop0 n F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [drop0]
 | add p q hp hq=>simp [hp,hq]
 | mul_X p i hp=>
   rw [map_mul,eval_X,hp,map_mul,map_mul]
   refine congrArg (fun a:ℂ=>eval z (drop0 n p)*a) ?_
   exact Fin.cases (by simp [drop_X0]) (fun j=>by simp [drop_Xsucc]) i

#print axioms drop_numerator
#print axioms actual_zero_stability
#print axioms eval_drop0
end AdS5CFT4.Protected.SPOExact
