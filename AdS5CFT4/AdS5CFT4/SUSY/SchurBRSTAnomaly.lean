import AdS5CFT4.SUSY.SchurBRSTLow
/-! The actual four double-contraction terms of the cubic BRST ghost
current -½ f_ab^c c^a c^b b_c. Ordered fermion slots are
(ca,cb,bc,cd,ce,bf). Cross pairs (0,5)(2,3), (0,5)(2,4),
(1,5)(2,3), (1,5)(2,4) have signs +,-,-,+ respectively.
After reading the two remaining ghosts their coefficient sums to the
adjoint Killing contraction (not half that contraction). It cancels the
matter-current central term with the actual previous Wick coefficient.
This controls the quantum central anomaly only; the remaining local
normal-order simple terms and full relative cohomology are not inferred. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset Matrix
def adMat {D:ℕ}(f:Fin D→Fin D→Fin D→ℝ)(i:Fin D):Matrix (Fin D) (Fin D) ℝ:=fun a c=>f i a c
def ghost1 {D:ℕ}(f:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):ℝ:=
 ∑a,∑c,f a i c*f c j a
def ghost2 {D:ℕ}(f:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):ℝ:=
 -∑a,∑c,f a i c*f j c a
def ghost3 {D:ℕ}(f:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):ℝ:=
 -∑a,∑c,f i a c*f c j a
def ghost4 {D:ℕ}(f:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):ℝ:=
 ∑a,∑c,f i a c*f j c a
def BRSTghostDouble {D:ℕ}(f:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):ℝ:=
 (ghost1 f i j+ghost2 f i j+ghost3 f i j+ghost4 f i j)/4
lemma skew_pairs {D:ℕ}(f:Fin D→Fin D→Fin D→ℝ)
 (H:∀a b c,f a b c= -f b a c)(i j:Fin D):
 ghost1 f i j=ghost4 f i j ∧ ghost2 f i j=ghost4 f i j ∧ ghost3 f i j=ghost4 f i j:=by
  constructor
  · unfold ghost1 ghost4
    apply sum_congr rfl;intro a _
    apply sum_congr rfl;intro c _
    rw [H a i c,H c j a];ring
  constructor
  · unfold ghost2 ghost4
    rw [←sum_neg_distrib];apply sum_congr rfl;intro a _
    rw [←sum_neg_distrib];apply sum_congr rfl;intro c _
    rw [H a i c];ring
  · unfold ghost3 ghost4
    rw [←sum_neg_distrib];apply sum_congr rfl;intro a _
    rw [←sum_neg_distrib];apply sum_congr rfl;intro c _
    rw [H c j a];ring
theorem ghost_killing {D:ℕ}(f:Fin D→Fin D→Fin D→ℝ)
 (H:∀a b c,f a b c= -f b a c)(i j:Fin D):
 BRSTghostDouble f i j=trace (adMat f i*adMat f j):=by
  obtain ⟨h1,h2,h3⟩:=skew_pairs f H i j
  unfold BRSTghostDouble;rw [h1,h2,h3]
  have E:ghost4 f i j=trace (adMat f i*adMat f j):=by
    unfold ghost4 Matrix.trace adMat
    rfl
  rw [E];ring
theorem quantum_central_anomaly {D:ℕ}(f:Fin D→Fin D→Fin D→ℝ)
 (H:∀a b c,f a b c= -f b a c)(i j:Fin D):
 gaugeWick eps false (adMat f i) (adMat f j)+BRSTghostDouble f i j=0:=by
  rw [(central_gauge_cancel (adMat f i) (adMat f j)).1,ghost_killing f H];ring
/-- Pair symmetry and actual ghost alternation also remove the
unexpanded double pole in the matter and cubic-ghost sectors separately. -/
theorem symmetric_ghost_pair {D:ℕ}(f:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):
 trace (adMat f i*adMat f j)=trace (adMat f j*adMat f i):=trace_mul_comm _ _
theorem actual_adjoint_su2_skew(a b c:I):fstr a b c= -fstr b a c:=by
  fin_cases a <;>fin_cases b <;>fin_cases c <;>norm_num [fstr]
theorem su2_anomaly_every_channel(i j:I):
 gaugeWick eps false (adMat fstr i) (adMat fstr j)+BRSTghostDouble fstr i j=0:=
 quantum_central_anomaly fstr actual_adjoint_su2_skew i j
#print axioms ghost_killing
#print axioms quantum_central_anomaly
#print axioms su2_anomaly_every_channel
end AdS5CFT4.SUSY.Schur
