import AdS5CFT4.SUSY.SU2TwoLoopSingleSew
/-! Three differentiated SU(N) letters in every order in a
single cyclic trace. Actual projected cuts reduce to the
previous matrix-unit two-color-routing identity. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite (Mat Ix E d br PE)
variable {R:Type*}[CommRing R]
set_option backward.isDefEq.respectTransparency true
def gapRead{N:ℕ}(X Y Z:Mat N R)(P Q W:Mat N R):R:=trace (P*X*Q*Y*W*Z)
def gapLinear{N:ℕ}(X Y:Mat N R):Mat N R→ₗ[R]R:=
 (Matrix.traceLinearMap (Fin N) R R).comp ((LinearMap.mulLeft R X).comp (LinearMap.mulRight R Y))
lemma gapLinear_apply{N:ℕ}(X Y M:Mat N R):gapLinear X Y M=trace (X*M*Y):=by
 simp [gapLinear,mul_assoc]
theorem projected_read{N:ℕ}(α:R)(C B X Y Z:Mat N R):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*trace (PE α p*X*PE α q*Y*PE α r*Z))=
 singleRead C B X Y Z:=by
 change (∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*gapRead X Y Z (PE α p) (PE α q) (PE α r))=_
 unfold singleRead
 rw [drop_three α C B (gapRead X Y Z)]
 · rfl
 · intro V W;refine ⟨gapLinear 1 (X*V*Y*W*Z),?_⟩
   intro U;rw [gapLinear_apply];simp [gapRead,mul_assoc]
 · intro U W;refine ⟨gapLinear (U*X) (Y*W*Z),?_⟩
   intro V;rw [gapLinear_apply];simp [gapRead,mul_assoc]
 · intro U V;refine ⟨gapLinear (U*X*V*Y) Z,?_⟩
   intro W;rw [gapLinear_apply];rfl
lemma core_swap{N:ℕ}(C B:Mat N R)(p q r:Ix N):
 core C B q p r= -core C B p q r:=by
 have H:br (E (d q)) (E (d p))= - (br (E (d p)) (E (d q)):Mat N R):=by unfold br;abel
 have J:br (-(br (E (d p)) (E (d q)):Mat N R)) B= -br (br (E (d p)) (E (d q))) B:=by
   unfold br;noncomm_ring
 unfold core;rw [H,J,mul_neg,Matrix.trace_neg]
lemma trace_rotate_three{N:ℕ}(P Q W X Y Z:Mat N R):
 trace (P*X*W*Y*Q*Z)=trace (Q*Z*P*X*W*Y):=by
 rw [show P*X*W*Y*Q*Z=(P*X*W*Y)*(Q*Z) from by simp [mul_assoc],
    Matrix.trace_mul_comm]
 simp [mul_assoc]
theorem projected_reverse{N:ℕ}(α:R)(C B X Y Z:Mat N R):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*trace (PE α p*X*PE α r*Y*PE α q*Z))=
 -singleRead C B Z X Y:=by
 rw [Finset.sum_comm]
 have E(q p r:Ix N):
    core C B p q r*trace (PE α p*X*PE α r*Y*PE α q*Z)=
     -(core C B q p r*trace (PE α q*Z*PE α p*X*PE α r*Y)):=by
    rw [trace_rotate_three,core_swap];ring
 simp_rw [E,Finset.sum_neg_distrib]
 rw [projected_read]
#print axioms projected_read
#print axioms projected_reverse
end AdS5CFT4.SUSY.SU2TwoLoop
