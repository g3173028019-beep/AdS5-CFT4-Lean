import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
/-! Nonplanar SL(2) normal-ordered source, Beisert
hep-th/0307015 Eq(2.16),(2.22),(3.14). Actual bosonic matrices with
coefficients in any commutative ring (in particular the literal
MV polynomial Fock ring) have two independent sewings: both
derivatives hit the same trace, or two distinct traces. The
resulting split/join is not a planar permutation assumption. -/
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SL2Finite
variable {R:Type*}[CommRing R]
abbrev Mat(N:ℕ)(R:Type*):=Matrix (Fin N) (Fin N) R
abbrev Ix(N:ℕ):=Fin N×Fin N
def E{N:ℕ}(p:Ix N):Mat N R:=Matrix.single p.1 p.2 1
def d{N:ℕ}(p:Ix N):Ix N:=(p.2,p.1)
def br{N:ℕ}(A B:Mat N R):Mat N R:=A*B-B*A
lemma traceE{N:ℕ}(A:Mat N R)(p:Ix N):trace (A*E p)=A p.2 p.1:=by
 unfold Matrix.trace Matrix.diag E
 rw [Finset.sum_eq_single p.2]
 · simp
 · intro i _ I;exact Matrix.mul_single_apply_of_ne 1 p.1 p.2 i i I A
 · simp
lemma dualRead{N:ℕ}(A:Mat N R):
 (∑p:Ix N,trace (E p*A) • E (d p))=A:=by
 simp_rw [Matrix.trace_mul_comm (E _) _,traceE]
 ext i j
 simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,E,d]
 simp [Matrix.single,ite_and,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
lemma sandwich{N:ℕ}(A:Mat N R):
 (∑p:Ix N,E (d p)*A*E p)=A.trace • (1:Mat N R):=by
 ext i j
 have H(a b:Fin N):(((E (b,a):Mat N R)*A*E (a,b)):Mat N R) i j=if i=b∧j=b then A a a else 0:=by
   unfold E
   simp only [Matrix.single_mul_mul_single,one_mul,mul_one]
   by_cases P:i=b <;>by_cases Q:j=b<;>simp [Matrix.single,P,Q,Ne.symm]
 simp only [Matrix.sum_apply,Fintype.sum_prod_type,d,H,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
 rw [Finset.sum_comm]
 by_cases P:i=j
 · subst j
   simp only [and_self_iff]
   have J(b:Fin N):(∑a:Fin N,if i=b then A a a else 0)=if i=b then A.trace else 0:=by
    by_cases Q:i=b<;>simp [Q,Matrix.trace,Matrix.diag]
   simp [J]
 · have J(b:Fin N):¬(i=b∧j=b):=fun h=>P (h.1.trans h.2.symm)
   simp [J,P]
lemma multiply_sew{N:ℕ}(A B:Mat N R):
 (∑p:Ix N,trace (E (d p)*A*E p*B))=A.trace*B.trace:=by
 rw [←Matrix.trace_sum,←Finset.sum_mul,sandwich,smul_mul_assoc,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul]
lemma trace_br_sew{N:ℕ}(A U V:Mat N R):
 trace (br A U*V)=trace (U*br V A):=by
 unfold br
 rw [sub_mul,mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_mul_cycle A U V,mul_assoc U A V,Matrix.trace_mul_comm (V*A) U]
lemma br_linear{N:ℕ}(A:Mat N R)(c:R)(X Y:Mat N R):
 br A (c • X+Y)=c • br A X+br A Y:=by
 unfold br;rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_sub];abel
def brL{N:ℕ}(A:Mat N R):Mat N R→ₗ[R]Mat N R where
 toFun X:=br A X
 map_add' X Y:=by unfold br;rw [mul_add,add_mul];abel
 map_smul' c X:=by unfold br;rw [mul_smul_comm,smul_mul_assoc,smul_sub];rfl
def rightRead{N:ℕ}(A:Mat N R):Mat N R→ₗ[R]R:=
 (Matrix.traceLinearMap (Fin N) R R).comp (LinearMap.mulLeft R A)
lemma fusion{N:ℕ}(A B:Mat N R):
 (∑p:Ix N,trace (E (d p)*A)*trace (E p*B))=trace (A*B):=by
 change (∑p:Ix N,trace (E (d p)*A)*trace (E p*B))=rightRead A B
 conv_rhs=>rw [←dualRead B,map_sum]
 simp only [map_smul]
 apply Finset.sum_congr rfl;intro p _
 change _=trace (E p*B)*trace (A*E (d p))
 rw [Matrix.trace_mul_comm (E (d p)) A,mul_comm]
/-- Exact sewing when the two derivative insertions occurred in
a common cyclic trace: X and Y are the intervening chains. -/
theorem split{N:ℕ}(A B X Y:Mat N R):
 (∑p:Ix N,∑q:Ix N,trace (br A (E (d p))*br B (E (d q)))*
  trace (E p*X*E q*Y))=
 trace (A*X)*trace (B*Y)+trace (B*X)*trace (A*Y)-
 trace (B*A*X)*trace Y-trace X*trace (Y*A*B):=by
 rw [Finset.sum_comm]
 have H(q:Ix N):
   (∑p:Ix N,trace (br A (E (d p))*br B (E (d q)))*trace (E p*X*E q*Y))=
   trace (br (br B (E (d q))) A*(X*E q*Y)):=by
    have J(p:Ix N):
      trace (br A (E (d p))*br B (E (d q)))=trace (E (d p)*br (br B (E (d q))) A):=trace_br_sew _ _ _
    simp_rw [J,mul_assoc]
    rw [fusion]
 simp_rw [H]
 have K(q:Ix N):trace (br (br B (E (d q))) A*(X*E q*Y))=
   trace (E (d q)*(A*X)*E q*(Y*B))-
   trace (E (d q)*(B*A*X)*E q*Y)-
   trace (E (d q)*X*E q*(Y*A*B))+
   trace (E (d q)*(B*X)*E q*(Y*A)):=by
    have D:br (br B (E (d q))) A*(X*E q*Y)=
       B*(E (d q)*(A*X)*E q*Y)-E (d q)*(B*A*X)*E q*Y-
       (A*B)*(E (d q)*X*E q*Y)+A*(E (d q)*(B*X)*E q*Y):=by
     unfold br;noncomm_ring
    rw [D]
    simp only [Matrix.trace_add,Matrix.trace_sub]
    rw [Matrix.trace_mul_comm B _,Matrix.trace_mul_comm (A*B) _,Matrix.trace_mul_comm A _]
    simp only [mul_assoc]
 simp only [K,Finset.sum_add_distrib,Finset.sum_sub_distrib,multiply_sew]
 rw [Matrix.trace_mul_comm Y B,Matrix.trace_mul_comm Y A]
 abel
/-- Distinct traces: the same actual normal-order term joins them. -/
theorem join{N:ℕ}(A B X Y:Mat N R):
 (∑p:Ix N,∑q:Ix N,trace (br A (E (d p))*br B (E (d q)))*
  trace (E p*X)*trace (E q*Y))=trace (br A X*br B Y):=by
 rw [Finset.sum_comm]
 have H(q:Ix N):
   (∑p:Ix N,trace (br A (E (d p))*br B (E (d q)))*trace (E p*X)*trace (E q*Y))=
   trace (br A X*br B (E (d q)))*trace (E q*Y):=by
    rw [←Finset.sum_mul]
    simp_rw [trace_br_sew]
    rw [fusion,Matrix.trace_mul_comm (br (br B (E (d q))) A) X,←trace_br_sew A X (br B (E (d q)))]
 simp_rw [H,Matrix.trace_mul_comm (br A X) _,trace_br_sew]
 rw [fusion]
 exact Matrix.trace_mul_comm _ _
#print axioms split
#print axioms join
end AdS5CFT4.SUSY.SL2Finite
