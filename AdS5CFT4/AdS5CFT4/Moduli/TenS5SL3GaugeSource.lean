import AdS5CFT4.Moduli.TenS5SL3GaugeMonomial
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
def disjointBlocks:BIdx→BIdx→Prop
 | .inl a,.inl b=>a≠b
 | .inr (i,_),.inr (j,_)=>i≠j
 | _,_=>True
instance(n m:BIdx):Decidable (disjointBlocks n m):=by cases n <;>cases m <;>simp only [disjointBlocks] <;>infer_instance
/-- True gauge action has no transition inside any same-axis
multiplicity block or singleton, including all off-Cartan generators. -/
lemma cert_gauge_noBlock(g:Pair15):∀n:BIdx,jSign g (oldLabel n)≠0→disjointBlocks (npartner g n) n:=by fin_cases g <;>decide
lemma actual_disjoint_zero(c:ℝ)(P Q:Mat3)(n m:BIdx)(h:disjointBlocks n m):blockMat c P Q n m=0:=by
 cases n <;>cases m
 all_goals simp [blockMat,disjointBlocks] at h ⊢
 all_goals intro E; exact (h E).elim
lemma actual_nweight_partner(g:Pair15)(n:BIdx):nweight g (npartner g n)= -nweight g n:=by
 unfold nweight;rw [actual_npartner_invol]
 have H:oldLabel (npartner g n)=jPartner g (oldLabel n):=by unfold npartner;rw [cert_SL3_labels.2]
 have S:((jSign g (jPartner g (oldLabel n)):ℤ):ℝ)= -(jSign g (oldLabel n):ℝ):=by exact_mod_cast (cert_j_sign g (oldLabel n)).1
 rw [H,S];ring
/-- Gauge generator traced against ANY true invariant block product
is identically zero, not inferred from residual symmetry alone. -/
theorem actual_gauge_block_trace_zero(g:Pair15)(c:ℝ)(P Q:Mat3):(ordinaryJ g*signedPush (blockMat c P Q)).trace=0:=by
 rw [←actual_pull_trace (ordinaryJ g*signedPush (blockMat c P Q)),actual_pull_mul,actual_pull_push,actual_pull_gauge]
 change (∑n:BIdx,(mono (npartner g) (nweight g)*blockMat c P Q) n n)=0
 simp_rw [actual_left_mono _ _ (actual_npartner_invol g)]
 have E(n:BIdx):nweight g (npartner g n)*blockMat c P Q (npartner g n) n=0:=by
   by_cases h:jSign g (oldLabel n)=0
   · rw [actual_nweight_partner];simp [nweight,h]
   · rw [actual_disjoint_zero c P Q _ _ (cert_gauge_noBlock g n h),mul_zero]
 simp_rw [E];simp
lemma actual_push_block_mul(c d:ℝ)(P Q R S:Mat3):signedPush (blockMat c P Q)*signedPush (blockMat d R S)=signedPush (blockMat (c*d) (P*R) (Q*S)):=by
 apply actual_signedPull_injective;rw [actual_pull_mul,actual_pull_push,actual_pull_push,actual_pull_push,actual_block_mul]
lemma actual_gauge_comm_block(g:Pair15)(c d:ℝ)(P Q R S:Mat3):(commM (ordinaryJ g) (signedPush (blockMat c P Q))*signedPush (blockMat d R S)).trace=0:=by
 unfold commM
 rw [Matrix.sub_mul,Matrix.trace_sub]
 have A:((ordinaryJ g*signedPush (blockMat c P Q))*signedPush (blockMat d R S)).trace=0:=by
   rw [Matrix.mul_assoc,actual_push_block_mul,actual_gauge_block_trace_zero]
 have B:((signedPush (blockMat c P Q)*ordinaryJ g)*signedPush (blockMat d R S)).trace=0:=by
   rw [Matrix.trace_mul_cycle,Matrix.trace_mul_comm (signedPush (blockMat d R S)*signedPush (blockMat c P Q)) (ordinaryJ g),actual_push_block_mul,actual_gauge_block_trace_zero]
 rw [A,B,sub_zero]
/-- Original BHS Eq4.11/4.13 scalar kinetic linear gauge variation at
A=0, arbitrary true moving P/Q jets (already bound in ScalarKinetic).
Both independent inverse-matrix variations give zero source. Tensor
rows Eq4.9/4.10 vanish at F=B=0. Standard invariant-action theorem
and known SO3×SO3 fixed set imply scalar-only consistent subsector. -/
theorem actual_SL3_noGauge_source(P Q Pd Qd:Mat3)(g:Pair15):
 (commM (ordinaryJ g) (sectorLower P Q)*signedPush (blockMat 0 Pd Qd)).trace=0∧
 (signedPush (blockMat 0 Qd Pd)*commM (ordinaryJ g) (sectorUpper P Q)).trace=0:=by
 unfold sectorLower sectorUpper
 constructor
 · exact actual_gauge_comm_block g 1 0 Q P Pd Qd
 · rw [Matrix.trace_mul_comm];exact actual_gauge_comm_block g 1 0 P Q Qd Pd
#print axioms actual_gauge_block_trace_zero
#print axioms actual_SL3_noGauge_source
end AdS5CFT4.Moduli.ChiralSL3
