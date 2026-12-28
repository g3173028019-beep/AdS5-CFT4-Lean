import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! Actual arbitrary-degree half-BPS Ward polynomial difference.
Four twisted restrictions are finite polynomial identities,
equivalently vanishing pointwise over an infinite field. Their
kernel is the single product of the four linear factors, with a
unique quotient whose two separate degrees drop by two. No
ansatz for the protected restriction or interacting coefficient
functions enters this algebraic theorem. -/
noncomputable section
open Polynomial
open scoped Polynomial.Bivariate
namespace AdS5CFT4.SUSY.MixedWard
def root2 {R:Type*}[CommRing R](a b:R):R[X]:=(X-C a)*(X-C b)
lemma root2_ne {R:Type*}[CommRing R][IsDomain R](a b:R):root2 a b≠0:=
 mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)
lemma root2_degree {R:Type*}[CommRing R][IsDomain R](a b:R):(root2 a b).natDegree=2:=by
 rw [root2,natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero b),natDegree_X_sub_C,natDegree_X_sub_C]
lemma root2_dvd {R:Type*}[CommRing R][IsDomain R]{a b:R}{P:R[X]}
 (ne:a≠b)(ha:P.eval a=0)(hb:P.eval b=0):root2 a b∣P:=by
 obtain ⟨Q,H⟩:=dvd_iff_isRoot.mpr (show IsRoot P a from ha)
 have E:=congrArg (eval b) H
 rw [eval_mul,eval_sub,eval_X,eval_C,hb] at E
 have z:Q.eval b=0:=(mul_eq_zero.mp E.symm).resolve_left (sub_ne_zero.mpr ne.symm)
 obtain ⟨T,J⟩:=dvd_iff_isRoot.mpr (show IsRoot Q b from z)
 refine ⟨T,?_⟩
 rw [H,J,root2,mul_assoc]

variable {K:Type*}[Field K]
def outer(a b:K):K[X][Y]:=root2 (C a) (C b)
def inner(a b:K):K[X][Y]:=C (root2 a b)
def wardProduct(a b:K):K[X][Y]:=outer a b*inner a b
lemma wardProduct_ne(a b:K):wardProduct a b≠0:=by
 exact mul_ne_zero (root2_ne _ _) (C_ne_zero.mpr (root2_ne _ _))
lemma wardProduct_degree(a b:K):(wardProduct a b).natDegree=2:=by
 rw [wardProduct,outer,inner,natDegree_mul (root2_ne _ _) (C_ne_zero.mpr (root2_ne a b)),root2_degree,natDegree_C,add_zero]

def FourZeros(P:K[X][Y])(a b:K):Prop:=
 P.eval (C a)=0∧P.eval (C b)=0∧P.map (evalRingHom a)=0∧P.map (evalRingHom b)=0
theorem four_factor {P:K[X][Y]}{a b:K}(ne:a≠b)(H:FourZeros P a b):
 ∃! Q:K[X][Y],P=wardProduct a b*Q:=by
 obtain ⟨T,ET⟩:=root2_dvd (R:=K[X]) (C_injective.ne ne) H.1 H.2.1
 have erase(c:K)(hc:P.map (evalRingHom c)=0):T.map (evalRingHom c)=0:=by
  have E:=congrArg (Polynomial.map (evalRingHom c)) ET
  rw [hc,Polynomial.map_mul] at E
  have A:(root2 (C a) (C b)).map (evalRingHom c)=root2 a b:=by simp [root2]
  rw [A] at E
  exact (mul_eq_zero.mp E.symm).resolve_left (root2_ne a b)
 have U:∀i:ℕ,root2 a b∣T.coeff i:=by
  intro i
  apply root2_dvd ne
  · have A:=congrArg (fun p:K[X]=>p.coeff i) (erase a H.2.2.1)
    simpa [coeff_map] using A
  · have A:=congrArg (fun p:K[X]=>p.coeff i) (erase b H.2.2.2)
    simpa [coeff_map] using A
 obtain ⟨Q,EQ⟩:=(C_dvd_iff_dvd_coeff _ _).mpr U
 have E:P=wardProduct a b*Q:=by rw [ET,EQ,wardProduct,outer,inner,mul_assoc]
 refine ⟨Q,E,?_⟩
 intro Q' HQ
 exact mul_left_cancel₀ (wardProduct_ne a b) (HQ.symm.trans E)

theorem factor_four {a b:K}(Q:K[X][Y]):FourZeros (wardProduct a b*Q) a b:=by
 unfold FourZeros wardProduct outer inner root2
 simp [eval_mul,eval_sub,Polynomial.map_mul,Polynomial.map_sub]

lemma swap_product(a b:K):Bivariate.swap (wardProduct a b)=wardProduct a b:=by
 have A:outer a b=(root2 a b).map C:=by simp [outer,root2]
 rw [wardProduct,A,map_mul,inner,Bivariate.swap_map_C,Bivariate.swap_C]
 rw [mul_comm]

def bidegLE(P:K[X][Y])(d:ℕ):Prop:=P.natDegree≤d∧(Bivariate.swap P).natDegree≤d
theorem quotient_bideg {P Q:K[X][Y]}{a b:K}{d:ℕ}(hd:2≤d)
 (H:P=wardProduct a b*Q)(deg:bidegLE P d):bidegLE Q (d-2):=by
 by_cases Z:Q=0
 · simp [Z,bidegLE]
 have E:P.natDegree=2+Q.natDegree:=by rw [H,natDegree_mul (wardProduct_ne a b) Z,wardProduct_degree]
 have Z':Bivariate.swap Q≠0:=fun h=>Z ((Bivariate.swap (R:=K)).injective (h.trans (map_zero _).symm))
 have E':(Bivariate.swap P).natDegree=2+(Bivariate.swap Q).natDegree:=by
  rw [H,map_mul,swap_product,natDegree_mul (wardProduct_ne a b) Z',wardProduct_degree]
 exact ⟨by have A:=deg.1;omega,by have A:=deg.2;omega⟩

theorem quotient_symmetric {P Q:K[X][Y]}{a b:K}(H:P=wardProduct a b*Q)
 (sym:Bivariate.swap P=P):Bivariate.swap Q=Q:=by
 rw [H,map_mul,swap_product] at sym
 exact mul_left_cancel₀ (wardProduct_ne a b) sym

/-- For degree two the quotient is constant in both genuinely
independent internal roots; this proof extends to arbitrary
higher degree instead of postulating the 22pp ansatz. -/
theorem quotient_degree_two {P Q:K[X][Y]}{a b:K}(H:P=wardProduct a b*Q)(deg:bidegLE P 2):
 ∃c:K,Q=CC c:=by
 obtain ⟨A,B⟩:=quotient_bideg (by decide : 2≤2) H deg
 have E:Q=C (Q.coeff 0):=eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero A)
 have F:Bivariate.swap Q=(Q.coeff 0).map C:=by
  conv_lhs=>rw [E]
  rw [Bivariate.swap_C]
 have D:(Q.coeff 0).natDegree=0:=by
  rw [F,natDegree_map_eq_of_injective C_injective] at B
  omega
 exact ⟨(Q.coeff 0).coeff 0,E.trans (congrArg C (eq_C_of_natDegree_eq_zero D))⟩

lemma zero_of_eval_all [Infinite K](P:K[X])(H:∀x:K,P.eval x=0):P=0:=by
 apply eq_zero_of_infinite_isRoot
 have E:{x:K|IsRoot P x}=Set.univ:=Set.eq_univ_iff_forall.mpr H
 rw [E];exact Set.infinite_univ

/-- The pointwise four twisted loci really imply the polynomial
identities; this needs an infinite coefficient field as in CFT. -/
theorem pointwise_four [Infinite K](P:K[X][Y])(a b:K)
 (H:∀x:K,P.evalEval x a=0∧P.evalEval x b=0∧P.evalEval a x=0∧P.evalEval b x=0):
 FourZeros P a b:=by
 refine ⟨zero_of_eval_all _ (fun x=>(H x).1),zero_of_eval_all _ (fun x=>(H x).2.1),?_,?_⟩
 · apply zero_of_eval_all
   intro x
   rw [map_evalRingHom_eval];exact (H x).2.2.1
 · apply zero_of_eval_all
   intro x
   rw [map_evalRingHom_eval];exact (H x).2.2.2

#print axioms pointwise_four
#print axioms four_factor
#print axioms quotient_bideg
#print axioms quotient_symmetric
#print axioms quotient_degree_two
end AdS5CFT4.SUSY.MixedWard
