import AdS5CFT4.Protected.FiniteColorScalarCommutatorSew
import AdS5CFT4.Protected.FiniteColorScalarBargmannVertex
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.SUSY.FullMixed (CPair)
open AdS5CFT4.SUSY.SL2Finite (Ix color)
open scoped Classical BigOperators
variable {K N:ℕ}
lemma actual_scalar_color_factor(F G:CPair N→ScalarPoly K N):
 (∑u:CPair N,∑v:CPair N,(color u.1 u.2 v.1 v.2-color u.2 u.1 v.1 v.2) • (F u*G v))=
 -(∑z:Ix N,(∑u:CPair N,scalarBrCoeff u.1 u.2 z.1 z.2 • F u)*(∑v:CPair N,scalarBrCoeff v.1 v.2 z.1 z.2 • G v)):=by
 have C (u v:CPair N):color u.1 u.2 v.1 v.2-color u.2 u.1 v.1 v.2=-(∑z:Ix N,scalarBrCoeff u.1 u.2 z.1 z.2*scalarBrCoeff v.1 v.2 z.1 z.2):=by
   rw [Fintype.sum_prod_type,actual_scalar_color_bracket]
 simp_rw [C,neg_smul,sum_smul,sum_neg_distrib]
 congr 1
 conv_lhs=>enter [2,u];rw [sum_comm]
 rw [sum_comm]
 apply sum_congr rfl;intro z _
 rw [Finset.sum_mul_sum]
 apply sum_congr rfl;intro u _
 apply sum_congr rfl;intro v _
 simp only [MvPolynomial.smul_eq_C_mul,map_mul];ring
def scalarPairGen(a b:Fin K)(z:Ix N):ScalarPoly K N:=∑k:Fin N,(X (a,z.1,k)*X (b,k,z.2)-X (b,z.1,k)*X (a,k,z.2))
def scalarPairLow(a b:Fin K)(z:Ix N)(F:ScalarPoly K N):ScalarPoly K N:=∑k:Fin N,(pderiv (b,k,z.2) (pderiv (a,z.1,k) F)-pderiv (a,k,z.2) (pderiv (b,z.1,k) F))
def scalarPairTerm(a b:Fin K)(F:ScalarPoly K N):ScalarPoly K N:=∑z:Ix N,scalarPairGen a b z*scalarPairLow a b z F
lemma actual_scalar_gen_sew(a b:Fin K)(z:Ix N):
 (∑u:CPair N,scalarBrCoeff u.1 u.2 z.1 z.2 • (X (a,u.1)*X (b,u.2):ScalarPoly K N))=scalarPairGen a b z:=by
 rw [Fintype.sum_prod_type,actual_scalar_bracket_sew]
 unfold scalarPairGen
 apply sum_congr rfl;intro k _
 rw [mul_comm (X (a,k,z.2)) (X (b,z.1,k))]
lemma actual_scalar_low_sew(a b:Fin K)(z:Ix N)(F:ScalarPoly K N):
 (∑u:CPair N,scalarBrCoeff u.1 u.2 z.1 z.2 • pderiv (b,u.2) (pderiv (a,u.1) F))=scalarPairLow a b z F:=by
 rw [Fintype.sum_prod_type,actual_scalar_bracket_sew]
 unfold scalarPairLow
 apply sum_congr rfl;intro k _
 rw [pderiv_comm (b,z.1,k) (a,k,z.2)]
theorem actual_scalar_contract_anti(a b:Fin K)(F:ScalarPoly K N):
 scalarPolyContract a b a b F-scalarPolyContract b a a b F= -scalarPairTerm a b F:=by
 have S:scalarPolyContract b a a b F=∑r:Ix N,∑s:Ix N,∑p:Ix N,∑q:Ix N,color s r p q • (X (a,r)*X (b,s)*pderiv (b,q) (pderiv (a,p) F)):=by
   unfold scalarPolyContract
   rw [sum_comm]
   apply sum_congr rfl;intro r _
   apply sum_congr rfl;intro s _
   apply sum_congr rfl;intro p _
   apply sum_congr rfl;intro q _
   rw [mul_comm (X (b,s)) (X (a,r))]
 rw [S,scalarPolyContract]
 simp_rw [←sum_sub_distrib,←sub_smul]
 let U(u:CPair N):ScalarPoly K N:=X (a,u.1)*X (b,u.2)
 let V(v:CPair N):ScalarPoly K N:=pderiv (b,v.2) (pderiv (a,v.1) F)
 have A:(∑u:CPair N,∑v:CPair N,(color u.1 u.2 v.1 v.2-color u.2 u.1 v.1 v.2) • (U u*V v))=
   ∑r:Ix N,∑s:Ix N,∑p:Ix N,∑q:Ix N,(color r s p q-color s r p q) • (X (a,r)*X (b,s)*pderiv (b,q) (pderiv (a,p) F)):=by
   rw [Fintype.sum_prod_type]
   apply sum_congr rfl;intro r _;apply sum_congr rfl;intro s _
   exact Fintype.sum_prod_type _
 rw [←A,actual_scalar_color_factor]
 unfold U V scalarPairTerm
 simp_rw [actual_scalar_gen_sew,actual_scalar_low_sew]
#print axioms actual_scalar_color_factor
#print axioms actual_scalar_gen_sew
#print axioms actual_scalar_low_sew
#print axioms actual_scalar_contract_anti
end AdS5CFT4.Protected.MultiFlavorJM
