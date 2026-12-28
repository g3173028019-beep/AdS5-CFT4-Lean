import AdS5CFT4.SUSY.SU2TwoLoopColorProjection
/-! Original BKS two-loop quadratic generator contraction,
Eq.(3.4) third term and (5.4),(5.5). The SU(N) adjoint basis
closure is equivalent to complete transposed matrix units:
the subtracted identity generator does not act on a commutator.
It yields −2N times the literal D2, not an extra planar ansatz. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
variable {R:Type*}[CommRing R]
set_option backward.isDefEq.respectTransparency false
def kappa{N:ℕ}(C:Mat N R)(p q:Ix N):R:=
 trace (C*br (E (d p)) (E (d q)))
lemma kappa_p{N:ℕ}(C:Mat N R)(p q:Ix N):
 kappa C p q=trace (E (d p)*br (E (d q)) C):=by
 unfold kappa;rw [Matrix.trace_mul_comm C,trace_br_first]
lemma kappa_q{N:ℕ}(C:Mat N R)(p q:Ix N):
 kappa C p q=trace (E (d q)*br C (E (d p))):=by
 unfold kappa;rw [Matrix.trace_mul_comm C,trace_br_sew]
lemma third_color{N:ℕ}(C D:Mat N R):
 (∑a:Ix N,trace (br C (E (d a))*br D (E a)))=
  2*trace C*trace D-2*(N:R)*trace (C*D):=by
 have J0(a:Ix N):br C (E (d a))*br D (E a)=
   C*(E (d a)*D*E a)-
   C*(E (d a)*E a)*D-
   E (d a)*(C*D)*E a+
   E (d a)*C*E a*D:=by unfold br;noncomm_ring
 rw [←Matrix.trace_sum]
 simp_rw [J0]
 rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,←Finset.sum_mul]
 -- The middle identity sum has an actual closed color loop.
 have Q:(∑a:Ix N,E (d a)*E a)=(N:R) • (1:Mat N R):=by
    simpa only [Matrix.mul_one,Matrix.trace_one,Fintype.card_fin,nsmul_eq_mul,mul_one] using sandwich (1:Mat N R)
 rw [sandwich,Q,sandwich,sandwich]
 simp only [Matrix.mul_one,Matrix.one_mul,smul_mul_assoc,mul_smul_comm,
   Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,
   Fintype.card_fin,nsmul_eq_mul,mul_one]
 ring
lemma original_quadratic_reduction{N:ℕ}(C:Mat N R)(p q:Ix N):
 -(2:R)*(∑a:Ix N,trace (br C (E (d a))*br (br (E (d p)) (E (d q))) (E a)))=
 -2*(N:R)*(-2*kappa C p q):=by
 rw [third_color,trace_br_zero,mul_zero,sub_eq_add_neg,kappa]
 ring
lemma pair_unproject{N:ℕ}(α:R)(C X Y:Mat N R):
 (∑p:Ix N,∑q:Ix N,kappa C p q*trace (PE α p*X*PE α q*Y))=
 ∑p:Ix N,∑q:Ix N,kappa C p q*trace (E p*X*E q*Y):=by
 rw [Finset.sum_comm]
 have M(q:Ix N): (∑p:Ix N,kappa C p q*trace (PE α p*X*PE α q*Y))=
   ∑p:Ix N,kappa C p q*trace (E p*X*PE α q*Y):=by
     simp only [kappa_p]
     simpa [smul_eq_mul,slRead,mul_assoc] using
       pe_selector α (br (E (d q)) C) (trace_br_zero _ _) (slRead X (PE α q) Y)
 simp_rw [M]
 rw [Finset.sum_comm]
 have cyc(p:Ix N)(Q:Mat N R):trace (E p*X*Q*Y)=trace (Q*Y*E p*X):=by
    rw [show E p*X*Q*Y=(E p*X)*(Q*Y) by simp [mul_assoc],Matrix.trace_mul_comm];simp [mul_assoc]
 apply Finset.sum_congr rfl;intro p _
 simp only [kappa_q,cyc]
 simpa only [smul_eq_mul,slRead,LinearMap.comp_apply,Matrix.traceLinearMap_apply,LinearMap.mulRight_apply,mul_assoc] using
   pe_selector α (br C (E (d p))) (trace_br_zero _ _) (slRead Y (E p) X)
theorem pair_sew{N:ℕ}(α:R)(C X Y:Mat N R):
 (∑p:Ix N,∑q:Ix N,kappa C p q*trace (PE α p*X*PE α q*Y))=
 trace (C*X)*trace Y-trace X*trace (Y*C):=by
 rw [pair_unproject,Finset.sum_comm]
 have H(q:Ix N):
  (∑p:Ix N,kappa C p q*trace (E p*X*E q*Y))=trace (br (E (d q)) C*X*E q*Y):=by
   simp_rw [kappa_p]
   have F:=fusion (br (E (d q)) C) (X*E q*Y)
   simp only [mul_assoc] at F ⊢;exact F
 simp_rw [H]
 have J(q:Ix N):trace (br (E (d q)) C*X*E q*Y)=
   trace (E (d q)*(C*X)*E q*Y)-trace (E (d q)*X*E q*(Y*C)):=by
   unfold br;simp only [sub_mul,Matrix.trace_sub]
   rw [show C*E (d q)*X*E q*Y=C*(E (d q)*X*E q*Y) by simp [mul_assoc],
     Matrix.trace_mul_comm C]
   simp [mul_assoc]
 simp_rw [J]
 rw [Finset.sum_sub_distrib,multiply_sew,multiply_sew]
#print axioms third_color
#print axioms original_quadratic_reduction
#print axioms pair_sew
end AdS5CFT4.SUSY.SU2TwoLoop
