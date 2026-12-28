import AdS5CFT4.SUSY.SL2FiniteFock
/-! Actual SU center subtraction for every derivative matrix
letter, independent of word length. The trace-free derivative
of Ẑ has one extra identity packet; the full two original
adjoint-commutator color sums kill that packet exactly. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL2Finite
variable {R:Type*}[CommRing R]
def PE{N:ℕ}(α:R)(p:Ix N):Mat N R:=E p-(α*(trace (E p))) • (1:Mat N R)
lemma trace_br_zero{N:ℕ}(A B:Mat N R):trace (br A B)=0:=by
 unfold br;rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]
lemma dualRev{N:ℕ}(A:Mat N R):(∑p:Ix N,trace (E (d p)*A) • E p)=A:=by
 simp_rw [Matrix.trace_mul_comm (E _) _,traceE]
 ext i j
 simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,E,d]
 simp [Matrix.single,ite_and,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
lemma tracePeRead{N:ℕ}(α:R)(A:Mat N R)(h:trace A=0):
 (∑p:Ix N,trace (E (d p)*A) • PE α p)=A:=by
 simp only [PE,smul_sub,smul_smul,Finset.sum_sub_distrib,←Finset.sum_smul]
 rw [dualRev]
 have T:(∑p:Ix N,trace (E (d p)*A)*(α*trace (E p)))=α*trace A:=by
  calc
   _=α*(∑p:Ix N,trace (E (d p)*A)*trace (E p)):=by simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro p _;ring
   _=_:=by
    have E:∑p:Ix N,trace (E (d p)*A)*trace (E p)=trace (A*(1:Mat N R)):=by simpa using fusion A (1:Mat N R)
    rw [E,Matrix.mul_one]
 rw [T,h,mul_zero,zero_smul,sub_zero]
lemma pe_selector{N:ℕ}{W:Type*}[AddCommGroup W][Module R W]
 (α:R)(A:Mat N R)(hA:trace A=0)(L:Mat N R→ₗ[R]W):
 (∑p:Ix N,trace (E (d p)*A) • L (PE α p))=
  ∑p:Ix N,trace (E (d p)*A) • L (E p):=by
 simp only [←map_smul,←map_sum,tracePeRead α A hA,dualRev]
lemma dropPeLeft{N:ℕ}{W:Type*}[AddCommGroup W][Module R W]
 (α:R)(A B:Mat N R)(q:Ix N)(L:Mat N R→ₗ[R]W):
 (∑p:Ix N,trace (br A (E (d p))*br B (E (d q))) • L (PE α p))=
  ∑p:Ix N,trace (br A (E (d p))*br B (E (d q))) • L (E p):=by
 simp_rw [trace_br_sew]
 exact pe_selector α _ (trace_br_zero _ _) L
def slRead{N:ℕ}(X Y Z:Mat N R):Mat N R→ₗ[R]R:=
 (Matrix.traceLinearMap (Fin N) R R).comp
   ((LinearMap.mulRight R (X*Y*Z)))
def jRead{N:ℕ}(X:Mat N R)(q:R):Mat N R→ₗ[R]R:=
 q • (Matrix.traceLinearMap (Fin N) R R).comp (LinearMap.mulRight R X)
lemma dropPeSplit{N:ℕ}(α:R)(A B X Y:Mat N R)(q:Ix N)(Q:Mat N R):
 (∑p:Ix N,trace (br A (E (d p))*br B (E (d q)))*trace (PE α p*X*Q*Y))=
  ∑p:Ix N,trace (br A (E (d p))*br B (E (d q)))*trace (E p*X*Q*Y):=by
 simpa [slRead,smul_eq_mul,mul_assoc] using dropPeLeft α A B q (slRead X Q Y)
theorem split_projected{N:ℕ}(α:R)(A B X Y:Mat N R):
 (∑p:Ix N,∑q:Ix N,trace (br A (E (d p))*br B (E (d q)))*
 trace (PE α p*X*PE α q*Y))=
 trace (A*X)*trace (B*Y)+trace (B*X)*trace (A*Y)-
 trace (B*A*X)*trace Y-trace X*trace (Y*A*B):=by
 rw [Finset.sum_comm]
 simp_rw [dropPeSplit α A B X Y]
 have H(p q:Ix N):trace (br A (E (d p))*br B (E (d q)))*trace (E p*X*PE α q*Y)=
   trace (br B (E (d q))*br A (E (d p)))*trace (PE α q*Y*E p*X):=by
  rw [Matrix.trace_mul_comm (br A (E (d p))) _]
  congr 1
  rw [show E p*X*PE α q*Y=(E p*X)*(PE α q*Y) from by simp [mul_assoc],Matrix.trace_mul_comm]
  simp [mul_assoc]
 rw [Finset.sum_comm]
 simp_rw [H,dropPeSplit α B A Y X]
 have J(p q:Ix N):trace (br B (E (d q))*br A (E (d p)))*trace (E q*Y*E p*X)=
   trace (br A (E (d p))*br B (E (d q)))*trace (E p*X*E q*Y):=by
  rw [Matrix.trace_mul_comm (br B (E (d q))) _]
  congr 1
  rw [show E q*Y*E p*X=(E q*Y)*(E p*X) from by simp [mul_assoc],Matrix.trace_mul_comm]
  simp [mul_assoc]
 simp_rw [J]
 exact split A B X Y
lemma dropPeJoin{N:ℕ}(α:R)(A B X Y:Mat N R)(q:Ix N)(Q:Mat N R):
 (∑p:Ix N,trace (br A (E (d p))*br B (E (d q)))*trace (PE α p*X)*trace (Q*Y))=
  ∑p:Ix N,trace (br A (E (d p))*br B (E (d q)))*trace (E p*X)*trace (Q*Y):=by
 simpa [jRead,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using dropPeLeft α A B q (jRead X (trace (Q*Y)))
theorem join_projected{N:ℕ}(α:R)(A B X Y:Mat N R):
 (∑p:Ix N,∑q:Ix N,trace (br A (E (d p))*br B (E (d q)))*
 trace (PE α p*X)*trace (PE α q*Y))=trace (br A X*br B Y):=by
 rw [Finset.sum_comm]
 simp_rw [dropPeJoin α A B X Y]
 have H(p q:Ix N):
   trace (br A (E (d p))*br B (E (d q)))*trace (E p*X)*trace (PE α q*Y)=
   trace (br B (E (d q))*br A (E (d p)))*trace (PE α q*Y)*trace (E p*X):=by
  rw [Matrix.trace_mul_comm (br A (E (d p))) _];ring
 rw [Finset.sum_comm]
 simp_rw [H,dropPeJoin α B A Y X]
 have J(p q:Ix N):
   trace (br B (E (d q))*br A (E (d p)))*trace (E q*Y)*trace (E p*X)=
   trace (br A (E (d p))*br B (E (d q)))*trace (E p*X)*trace (E q*Y):=by
  rw [Matrix.trace_mul_comm (br B (E (d q))) _];ring
 simp_rw [J]
 exact join A B X Y
#print axioms split_projected
#print axioms join_projected
end AdS5CFT4.SUSY.SL2Finite
