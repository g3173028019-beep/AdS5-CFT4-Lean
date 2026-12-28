import AdS5CFT4.SUSY.SU2TwoLoopPairColor
import AdS5CFT4.SUSY.SU2TwoLoopProjectedSew
/-! Actual nonplanar three-derivative splitting/joining when
two derivatives hit a length-2 trace and the remaining one
a distinct trace. The two-leg pure differentiated trace
must be symmetric, while the other pair joins via three
nested adjoint actions. These contractions retain N exactly. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
variable {R:Type*}[CommRing R]
set_option backward.isDefEq.respectTransparency false
def pqRead{N:ℕ}(A P Q T:Mat N R):R:=trace (P*Q)*trace (T*A)
def prRead{N:ℕ}(A P Q T:Mat N R):R:=trace (P*T)*trace (Q*A)
lemma pq_projected{N:ℕ}(α:R)(C B A:Mat N R):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*pqRead A (PE α p) (PE α q) (PE α r))=
 ∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*pqRead A (E p) (E q) (E r):=by
 apply drop_three
 · intro V W;refine ⟨jRead V (trace (W*A)),?_⟩
   intro U;simp [jRead,pqRead,mul_comm]
 · intro U W;refine ⟨jRead U (trace (W*A)),?_⟩
   intro V;simp [jRead,pqRead,mul_comm,Matrix.trace_mul_comm V U]
 · intro U V;refine ⟨jRead A (trace (U*V)),?_⟩
   intro W;simp [jRead,pqRead]
lemma pr_projected{N:ℕ}(α:R)(C B A:Mat N R):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*prRead A (PE α p) (PE α q) (PE α r))=
 ∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*prRead A (E p) (E q) (E r):=by
 apply drop_three
 · intro V W;refine ⟨jRead W (trace (V*A)),?_⟩
   intro U;simp [jRead,prRead,mul_comm]
 · intro U W;refine ⟨jRead A (trace (U*W)),?_⟩
   intro V;simp [jRead,prRead]
 · intro U V;refine ⟨jRead U (trace (V*A)),?_⟩
   intro W;simp [jRead,prRead,mul_comm,Matrix.trace_mul_comm W U]
/-- The commutator in the two same-trace legs contracts a
symmetric (in p,q) packet; the result is zero without dividing
by 2, since [E,E]=0 and matrix-unit fusion itself vanishes. -/
theorem pq_zero{N:ℕ}(α:R)(C B A:Mat N R):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*pqRead A (PE α p) (PE α q) (PE α r))=0:=by
 rw [pq_projected]
 have J(p q:Ix N):(∑r:Ix N,core C B p q r*pqRead A (E p) (E q) (E r))=
   trace (E p*E q)*trace (br (br (br (E (d p)) (E (d q))) B) C*A):=by
   unfold pqRead
   simp only [core_r]
   rw [show (∑r:Ix N,trace (E (d r)*br (br (br (E (d p)) (E (d q))) B) C)*(trace (E p*E q)*trace (E r*A)))=
      trace (E p*E q)*(∑r:Ix N,trace (E (d r)*br (br (br (E (d p)) (E (d q))) B) C)*trace (E r*A)) by
       rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro r _;ring, fusion]
 simp_rw [J]
 have L(p q:Ix N):trace (br (br (br (E (d p)) (E (d q))) B) C*A)=
    kappa (br B (br C A)) p q:=by
   rw [trace_br_first,trace_br_first,kappa,Matrix.trace_mul_comm]
 simp_rw [L,mul_comm (trace (E _*E _)) (kappa _ _ _)]
 have H:=pair_sew (0:R) (br B (br C A)) 1 1
 simp only [PE,zero_mul,zero_smul,sub_zero,Matrix.mul_one,Matrix.one_mul,trace_br_zero,zero_mul,mul_zero,sub_zero] at H
 exact H
lemma adjoint_three{N:ℕ}(A B C:Mat N R):
 (∑r:Ix N,trace (br A (br B (br C (E (d r))))*E r))=
 (N:R)*trace (A*br B C):=by
 have J(r:Ix N):br A (br B (br C (E (d r))))*E r=
    A*B*C*(E (d r)*E r)-A*B*(E (d r)*C*E r)-
    A*C*(E (d r)*B*E r)+A*(E (d r)*(C*B)*E r)-
    B*C*(E (d r)*A*E r)+B*(E (d r)*(C*A)*E r)+
    C*(E (d r)*(B*A)*E r)-E (d r)*(C*B*A)*E r:=by unfold br;noncomm_ring
 simp only [J,Matrix.trace_add,Matrix.trace_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   ←Matrix.trace_sum,←Finset.mul_sum]
 have Q:(∑r:Ix N,E (d r)*E r)=(N:R) • (1:Mat N R):=by
   simpa only [Matrix.mul_one,Matrix.trace_one,Fintype.card_fin,nsmul_eq_mul,mul_one] using sandwich (1:Mat N R)
 rw [Q,sandwich,sandwich,sandwich,sandwich,sandwich,sandwich,sandwich]
 simp only [Matrix.trace_smul,Matrix.one_mul,Matrix.mul_one,mul_smul_comm,smul_mul_assoc,smul_eq_mul,
  Matrix.trace_one,Fintype.card_fin,br,Matrix.mul_sub,Matrix.trace_sub]
 rw [Matrix.trace_mul_comm C B,Matrix.trace_mul_comm C A,Matrix.trace_mul_comm B A]
 have H:trace (C*B*A)=trace (A*C*B):=by
   rw [Matrix.trace_mul_comm (C*B) A];simp only [mul_assoc]
 rw [H]
 simp only [mul_assoc]
 ring
theorem pr_join{N:ℕ}(α:R)(C B A:Mat N R):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*prRead A (PE α p) (PE α q) (PE α r))=
 (N:R)*trace (A*br B C):=by
 rw [pr_projected]
 have H(p:Ix N):
 (∑q:Ix N,∑r:Ix N,core C B p q r*prRead A (E p) (E q) (E r))=
   ∑r:Ix N,trace (E (d p)*br A (br B (br C (E (d r)))))*trace (E p*E r):=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro r _
    unfold prRead
    simp only [core_q]
    have H0(q:Ix N):trace (E (d q)*br (br B (br C (E (d r)))) (E (d p)))*(trace (E p*E r)*trace (E q*A))=
       trace (E p*E r)*(trace (E (d q)*br (br B (br C (E (d r)))) (E (d p)))*trace (E q*A)):=by ring
    simp_rw [H0];rw [←Finset.mul_sum,fusion,trace_br_sew,mul_comm]
 simp_rw [H]
 rw [Finset.sum_comm]
 simp_rw [fusion]
 exact adjoint_three A B C
lemma qr_join{N:ℕ}(α:R)(C B A:Mat N R):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*trace (PE α q*PE α r)*trace (PE α p*A))=
 -(N:R)*trace (A*br B C):=by
 rw [Finset.sum_comm]
 have H(q p r:Ix N):core C B p q r*trace (PE α q*PE α r)*trace (PE α p*A)=
   -(core C B q p r*prRead A (PE α q) (PE α p) (PE α r)):=by rw [core_swap,prRead];ring
 simp_rw [H,Finset.sum_neg_distrib,pr_join]
 ring
#print axioms pq_zero
#print axioms adjoint_three
#print axioms pr_join
#print axioms qr_join
end AdS5CFT4.SUSY.SU2TwoLoop
