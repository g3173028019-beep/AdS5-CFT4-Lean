import AdS5CFT4.SUSY.SchurKillingAdSAdjoint
import AdS5CFT4.SUSY.SchurKillingSphereVectors
/-! Actual ten-dimensional chiral Dirac bilinear on independent
product Killing-spinor factors. Reads both AdS and S5 components
from the original 32x32 Clifford matrices. No assumption of
factorization of the interacting QFT or of supercharge algebras. -/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin
open SpinBilinear

def diracH10:M32:=oddA diracH
lemma pair_left_block(A:M32)(u v:V16):
 pair (left u) (left v) A=pair u v (A.submatrix Sum.inl Sum.inl):=by
 simp [pair,left,Fintype.sum_sum_type,Matrix.submatrix_apply]
lemma pair_kron(A B:M)(u v a b:V4):
 pair (tens u a) (tens v b) (A ⊗ₖ B)=pair u v A*pair a b B:=by
 simp only [pair,tens,Fintype.sum_prod_type,Matrix.kronecker_apply,star_mul]
 simp_rw [Finset.sum_mul]
 simp_rw [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i hi
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro j hj
 apply Finset.sum_congr rfl;intro k hk
 apply Finset.sum_congr rfl;intro l hl
 ring
lemma GALower_odd(i:Fin 5):GALower i=oddA (gLower i):=by
 unfold GALower GA gLower oddA
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 rw [Matrix.fromBlocks_smul]
 simp only [aK_smul,smul_zero]
theorem actual_AdS_product(u v a b:V4)(i:Fin 5):
 pair (left (tens u a)) (left (tens v b)) (diracH10*GALower i)=
 pair u v (1:M)*aCurrent a b i:=by
 rw [diracH10,GALower_odd,aa,pair_left_block]
 change pair (tens u a) (tens v b) ((1:M) ⊗ₖ (diracH*gLower i))=_
 rw [pair_kron]
 rfl
lemma aKsK_read(A B:M):aK A*sK B=B⊗ₖ A:=by
 rw [aK,sK,←Matrix.mul_kronecker_mul,one_mul,mul_one]
theorem actual_Sphere_product(u v a b:V4)(i:Fin 5):
 pair (left (tens u a)) (left (tens v b)) (diracH10*GS i)=
 (-Complex.I)*pair u v (τ i)*pair a b diracH:=by
 rw [diracH10,GS,oddA,oddS,Matrix.fromBlocks_multiply,pair_left_block]
 simp only [zero_mul,add_zero,zero_add,mul_smul_comm]
 change pair (tens u a) (tens v b) ((-Complex.I) • (aK diracH*sK (τ i)))=_
 rw [aKsK_read,pair_smul,pair_kron]
 ring
/-- Real background sphere scalar bilinear in the positive-half
extrinsic trivialization equals the actual 4-component inner product. -/
theorem sphere_overlap(u v:V4)(x:SphereSpin.Vec):
 pair (sphereSeed u x) (sphereSeed v x) 1=pair u v (1:M):=by
 unfold sphereSeed liftSeed
 simp [pair,Fintype.sum_sum_type,Matrix.one_apply,ite_mul,mul_ite]
/-- The radial eigenprojector does not create an independent Dirac
scalar on either sign-half; same-radial-sign spinors are H-null. -/
lemma radial_Hnull(u v:V4)(e:ℂ)(he:e=1∨e= -1)
 (hu:rGamma *ᵥ u=e • u)(hv:rGamma *ᵥ v=e • v):
 pair u v diracH=0:=by
 have E:pair (rGamma *ᵥ u) v diracH= -(pair u (rGamma *ᵥ v) diracH):=by
  rw [left_mul,right_mul,←lower_radial,lower_adjoint,pair_neg]
 rw [hu,hv,pair_left_smul,pair_right_smul] at E
 rcases he with rfl|rfl
 · simp at E
   linear_combination E/2
 · simp at E
   linear_combination -E/2
lemma bx_Hskew(x:Boundary)(a c:V4):
 pair (bx x a) c diracH= -(pair a (bx x c) diracH):=by
 unfold bx
 have F(i:Fin 4):
  pair ((x i:ℝ) • (gLower i.castSucc *ᵥ a)) c diracH=
   -(pair a ((x i:ℝ) • (gLower i.castSucc *ᵥ c)) diracH):=by
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),
      pair_left_smul,pair_right_smul,left_mul,right_mul,lower_adjoint,pair_neg]
  have E:star (algebraMap ℝ ℂ (x i))=algebraMap ℝ ℂ (x i):=by
   change star (x i:ℂ)=(x i:ℂ);simp
  rw [E]
  change (x i:ℂ)*(-pair a c (diracH*gLower i.castSucc))= -((x i:ℂ)*pair a c (diracH*gLower i.castSucc))
  ring
 -- finite sums of actual vector components; induct over both instances
 have LF(s:Finset (Fin 4))(f:Fin 4→V4):
  pair (∑i∈s,f i) c diracH=∑i∈s,pair (f i) c diracH:=by
   classical
   induction s using Finset.induction_on with
   | empty=>simp [pair]
   | insert i s hi ih=>simp [Finset.sum_insert,hi,pair_left_add,ih]
 have RF(s:Finset (Fin 4))(f:Fin 4→V4):
  pair a (∑i∈s,f i) diracH=∑i∈s,pair a (f i) diracH:=by
   classical
   induction s using Finset.induction_on with
   | empty=>simp [pair]
   | insert i s hi ih=>simp [Finset.sum_insert,hi,pair_right_add,ih]
 rw [LF Finset.univ (fun i:Fin 4=>(x i:ℝ) • (gLower i.castSucc *ᵥ a)),
     RF Finset.univ (fun i:Fin 4=>(x i:ℝ) • (gLower i.castSucc *ᵥ c)),←Finset.sum_neg_distrib]
 exact Finset.sum_congr rfl (fun i _=>F i)
#print axioms actual_AdS_product
#print axioms actual_Sphere_product
#print axioms sphere_overlap
#print axioms radial_Hnull
#print axioms bx_Hskew
end AdS5CFT4.SUSY.IIBSpin
