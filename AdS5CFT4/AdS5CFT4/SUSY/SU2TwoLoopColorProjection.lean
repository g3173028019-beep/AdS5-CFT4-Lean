import AdS5CFT4.SUSY.SL2FiniteSU
/-! BKS hep-th/0303060v4 Eq.(3.4), original D4 three-leg
normal-ordered vertex. Before any spin-bit routing, the
literal adjoint color coefficient is
Tr([C,E_r^t] [[E_p^t,E_q^t],B]), C=[φ,Z], B=Z or φ.
Cyclicity places every differentiated color packet against
a trace-free commutator. Thus independent center projections
on *all three* input legs disappear exactly. No rank limit
and no assumption of trace-label independence. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite (Mat Ix E d br PE pe_selector trace_br_zero trace_br_sew)
set_option backward.isDefEq.respectTransparency false
variable {R:Type*}[CommRing R]
lemma trace_br_first{N:ℕ}(A B C:Mat N R):
 trace (br A B*C)=trace (A*br B C):=by
 rw [trace_br_sew,Matrix.trace_mul_comm B (br C A),trace_br_sew]
def core{N:ℕ}(C B:Mat N R)(p q r:Ix N):R:=
 trace (br C (E (d r))*br (br (E (d p)) (E (d q))) B)
lemma core_p{N:ℕ}(C B:Mat N R)(p q r:Ix N):
 core C B p q r=
 trace (E (d p)*br (E (d q)) (br B (br C (E (d r))))):=by
 unfold core
 rw [Matrix.trace_mul_comm (br C (E (d r))) _,trace_br_first,trace_br_first]
lemma core_q{N:ℕ}(C B:Mat N R)(p q r:Ix N):
 core C B p q r=
 trace (E (d q)*br (br B (br C (E (d r)))) (E (d p))):=by
 unfold core
 rw [Matrix.trace_mul_comm (br C (E (d r))) _,trace_br_first,trace_br_sew]
lemma core_r{N:ℕ}(C B:Mat N R)(p q r:Ix N):
 core C B p q r=
 trace (E (d r)*br (br (br (E (d p)) (E (d q))) B) C):=by
 unfold core;rw [trace_br_sew]
lemma drop_p{N:ℕ}(α:R)(C B:Mat N R)(q r:Ix N)(F:Mat N R→ₗ[R]R):
 (∑p,core C B p q r*F (PE α p))=∑p,core C B p q r*F (E p):=by
 simp_rw [core_p]
 simpa only [smul_eq_mul] using pe_selector α _ (trace_br_zero _ _) F
lemma drop_q{N:ℕ}(α:R)(C B:Mat N R)(p r:Ix N)(F:Mat N R→ₗ[R]R):
 (∑q,core C B p q r*F (PE α q))=∑q,core C B p q r*F (E q):=by
 simp_rw [core_q]
 simpa only [smul_eq_mul] using pe_selector α _ (trace_br_zero _ _) F
lemma drop_r{N:ℕ}(α:R)(C B:Mat N R)(p q:Ix N)(F:Mat N R→ₗ[R]R):
 (∑r,core C B p q r*F (PE α r))=∑r,core C B p q r*F (E r):=by
 simp_rw [core_r]
 simpa only [smul_eq_mul] using pe_selector α _ (trace_br_zero _ _) F
theorem drop_three{N:ℕ}(α:R)(C B:Mat N R)(F:Mat N R→Mat N R→Mat N R→R)
 (ha:∀V W:Mat N R,∃L:Mat N R→ₗ[R]R,∀U,L U=F U V W)
 (hb:∀U W:Mat N R,∃L:Mat N R→ₗ[R]R,∀V,L V=F U V W)
 (hc:∀U V:Mat N R,∃L:Mat N R→ₗ[R]R,∀W,L W=F U V W):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*F (PE α p) (PE α q) (PE α r))=
  ∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*F (E p) (E q) (E r):=by
 calc
  _=∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*F (PE α p) (PE α q) (E r):=by
    apply Finset.sum_congr rfl;intro p _
    apply Finset.sum_congr rfl;intro q _
    obtain ⟨L,H⟩:=hc (PE α p) (PE α q)
    simp only [←H,drop_r]
  _=∑p:Ix N,∑r:Ix N,∑q:Ix N,core C B p q r*F (PE α p) (PE α q) (E r):=by
    apply Finset.sum_congr rfl;intro p _;rw [Finset.sum_comm]
  _=∑p:Ix N,∑r:Ix N,∑q:Ix N,core C B p q r*F (PE α p) (E q) (E r):=by
    apply Finset.sum_congr rfl;intro p _
    apply Finset.sum_congr rfl;intro r _
    obtain ⟨L,H⟩:=hb (PE α p) (E r)
    simp only [←H,drop_q]
  _=∑r:Ix N,∑p:Ix N,∑q:Ix N,core C B p q r*F (PE α p) (E q) (E r):=by rw [Finset.sum_comm]
  _=∑r:Ix N,∑q:Ix N,∑p:Ix N,core C B p q r*F (PE α p) (E q) (E r):=by
    apply Finset.sum_congr rfl;intro r _;rw [Finset.sum_comm]
  _=∑r:Ix N,∑q:Ix N,∑p:Ix N,core C B p q r*F (E p) (E q) (E r):=by
    apply Finset.sum_congr rfl;intro r _
    apply Finset.sum_congr rfl;intro q _
    obtain ⟨L,H⟩:=ha (E q) (E r)
    simp only [←H,drop_p]
  _=∑r:Ix N,∑p:Ix N,∑q:Ix N,core C B p q r*F (E p) (E q) (E r):=by
    apply Finset.sum_congr rfl;intro r _;rw [Finset.sum_comm]
  _=∑p:Ix N,∑r:Ix N,∑q:Ix N,core C B p q r*F (E p) (E q) (E r):=by rw [Finset.sum_comm]
  _=∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*F (E p) (E q) (E r):=by
    apply Finset.sum_congr rfl;intro p _;rw [Finset.sum_comm]
#print axioms drop_three
end AdS5CFT4.SUSY.SU2TwoLoop
