import AdS5CFT4.Protected.AllBridgePolarizationMeasure
import AdS5CFT4.Protected.AllBridgeMultiParticleGram
import Mathlib.Algebra.Polynomial.Roots

/-! All bridges of the physical traceless three-matrix Gaussian
measure. Equality is proved for the entire polarized polynomial:
center removal commutes with matrix addition, scalar multiplication
and adjoint, so every original k-line coefficient is invariant on
center-ground states. The original unconstrained three-matrix
measure remains intact. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Matrix MeasureTheory
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open AdS5CFT4.Protected.SingleParticle (projectedSingle projected_center_ground)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma center_scalar_action(c:ℂ)(A:Mat N):tracelessPart (c • A)=c • tracelessPart A:=by
 ext i j
 simp [tracelessPart,Matrix.trace_smul,Matrix.smul_apply,smul_eq_mul,mul_div_assoc]
 ring

lemma center_adjoint_action(A:Mat N):tracelessPart Aᴴ=(tracelessPart A)ᴴ:=by
 unfold tracelessPart
 rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.trace_conjTranspose,Matrix.conjTranspose_one]
 congr 1
 simp

lemma literal_matrix_line(S:P N)(A B:Mat N)(t:ℂ):
 (polarizedLine S A B).eval t=eval (fun e=>(A+t•Bᴴ) e.1 e.2) S:=by
 rw [polarizedLine,literal_line_eval]
 unfold directionalValue
 congr 1

theorem entire_centered_line(S:P N)(hS:centerDeriv S=0)(A B:Mat N):
 polarizedLine S A B=polarizedLine S (tracelessPart A) (tracelessPart B):=by
 apply Polynomial.funext
 intro t
 rw [literal_matrix_line,literal_matrix_line]
 calc
  _=eval (fun e=>tracelessPart (A+t•Bᴴ) e.1 e.2) S:=by
   exact eval_ground_center S hS (fun e=>(A+t•Bᴴ) e.1 e.2)
  _=_:=by rw [center_sum,center_scalar_action,center_adjoint_action]

theorem every_centered_bridge_coefficient(k:ℕ)(S:P N)(hS:centerDeriv S=0)(A B:Mat N):
 multiShortPolar k S A B=multiShortPolar k S (tracelessPart A) (tracelessPart B):=by
 unfold multiShortPolar
 rw [entire_centered_line S hS A B]

/-- Every k-bridge integral uses three true independent matrix slots,
the original anti-holomorphic short polynomial's kth coefficient
and true traceless projections. The degree selection s+p=t+2k
is imposed when reading it as a physical external color factor. -/
theorem literal_all_centered_bridges(k:ℕ)(S F G:P N)
 (hs:centerDeriv S=0)(hf:centerDeriv F=0)(hg:centerDeriv G=0):
 multiJoinedWick k S F G=∫z:Fin 3×Edge N→ℂ,
 multiShortPolar k S (triCenter z 0) (triCenter z 1)*
  conj (eval (fun e=>triCenter z 1 e.1 e.2+triCenter z 2 e.1 e.2) F)*
  eval (fun e=>triCenter z 0 e.1 e.2+triCenter z 2 e.1 e.2) G
  ∂Gaussian.ensemble (Fin 3×Edge N):=by
 rw [literal_all_bridge_raw_measure]
 apply integral_congr_ae
 filter_upwards [] with z
 rw [every_centered_bridge_coefficient k S hs,centered_long_B z F hf,centered_long_A z G hg]
 rfl

/-- Actual finite-rank physical selected half-BPS cubic in the
specified bridge channel, as a true multiparticle Gaussian Gram.
All three states are the previously constructed monic SPOs; both
incoming charges exceed 2, so there is no disconnected exception.
The physical nonrenormalization identification remains separate. -/
theorem true_all_bridge_dictionary(k s p t:ℕ)(hs:3≤s)(hp:3≤p)(ht:2≤t)
 (Ns:s≤N)(Np:p≤N)(Nt:t≤N)(charge:s+p=t+2*k)(ks:k≤s)(kp:k≤p):
 (∫z:Fin 3×Edge N→ℂ,
 multiShortPolar k (projectedSingle N s) (triCenter z 0) (triCenter z 1)*
  conj (eval (fun e=>triCenter z 1 e.1 e.2+triCenter z 2 e.1 e.2) (projectedSingle N p))*
  eval (fun e=>triCenter z 0 e.1 e.2+triCenter z 2 e.1 e.2) (projectedSingle N t)
  ∂Gaussian.ensemble (Fin 3×Edge N))=
 Gaussian.inner (projectedSingle N s*projectedSingle N p) (tTrace N 2^k*projectedSingle N t)/
  ((2:ℂ)^k*(k.factorial:ℂ)):=by
 rw [←literal_all_centered_bridges k _ _ _
   (projected_center_ground Ns (by omega)) (projected_center_ground Np (by omega)) (projected_center_ground Nt ht)]
 exact actual_all_bridge_SPO_gram k s p t hs hp ht Ns Np Nt

#print axioms entire_centered_line
#print axioms literal_all_centered_bridges
#print axioms true_all_bridge_dictionary
end AdS5CFT4.Protected.OneBridge
