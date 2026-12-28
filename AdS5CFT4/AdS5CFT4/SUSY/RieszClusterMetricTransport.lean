import AdS5CFT4.SUSY.RieszClusterLocalFrame
import AdS5CFT4.SUSY.RieszClusterOPEFlow
/-! Measured positive Gram and actual source transport in the local
invertible cluster frame. No normalization by an unmeasured nonorthogonal
trace basis or by internal eigenvalue gaps. For each original normalized
OPE source, its fixed-reference Riesz projection reads the same weight. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

lemma actual_frame_pair(W B:Mat J)(v w:J→ℂ):
    packetRead (W*ᵥv) B (W*ᵥw)=packetRead v (star W*B*W) w:=by
  unfold packetRead
  rw [star_mulVec,←dotProduct_mulVec,star_eq_conjTranspose,
    mulVec_mulVec,mulVec_mulVec]

lemma measured_frame_gram(W:Mat J)(v:J→ℂ):
    packetRead v (star W*W) v=((∑i,Complex.normSq ((W*ᵥv) i):ℝ):ℂ):=by
  have E:=actual_frame_pair W 1 v v
  rw [mul_one] at E
  unfold packetRead at E ⊢
  rw [one_mulVec] at E
  rw [←E]
  simp [dotProduct,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,Complex.star_def]

theorem actual_frame_gram_pos(W:Mat J)(U:W⁻¹*W=1)(v:J→ℂ)(N:v≠0):
    0<(packetRead v (star W*W) v).re:=by
  rw [measured_frame_gram,Complex.ofReal_re]
  have h:W*ᵥv≠0:=by
    intro E
    apply N
    calc
      _=(W⁻¹*W)*ᵥv:=by rw [U,one_mulVec]
      _=0:=by rw [←mulVec_mulVec,E,mulVec_zero]
  obtain ⟨i,hi⟩:∃i,(W*ᵥv) i≠0:=by
    by_contra! H
    exact h (funext H)
  apply lt_of_lt_of_le (Complex.normSq_pos.mpr hi)
  exact Finset.single_le_sum (fun k _=>Complex.normSq_nonneg _) (Finset.mem_univ i)

theorem actual_frame_state_bridge(W P P₀:Mat J)(T:W*P₀=P*W)
    (U:W*W⁻¹=1)(V:W⁻¹*W=1)(v w:J→ℂ):
    (P*ᵥ(W*ᵥv)=W*ᵥv ↔ P₀*ᵥv=v) ∧
    (P₀*ᵥ(W⁻¹*ᵥw)=W⁻¹*ᵥw ↔ P*ᵥw=w):=by
  have A:W⁻¹*P=P₀*W⁻¹:=by
    calc
      _=W⁻¹*P*(W*W⁻¹):=by rw [U,mul_one]
      _=W⁻¹*(P*W)*W⁻¹:=by noncomm_ring
      _=_:=by rw [←T,←mul_assoc,V,one_mul]
  constructor
  · rw [mulVec_mulVec,←T,←mulVec_mulVec]
    refine ⟨?_,fun h=>by rw [h]⟩
    intro E
    have F:=congrArg (fun x:J→ℂ=>W⁻¹*ᵥx) E
    simpa only [mulVec_mulVec,←Matrix.mul_assoc,V,one_mul,one_mulVec] using F
  · rw [mulVec_mulVec,←A,←mulVec_mulVec]
    refine ⟨?_,fun h=>by rw [h]⟩
    intro E
    have F:=congrArg (fun x:J→ℂ=>W*ᵥx) E
    simpa only [mulVec_mulVec,←Matrix.mul_assoc,U,one_mul,one_mulVec] using F

theorem actual_direct_cluster_OPE(W P P₀:Mat J)(T:W*P₀=P*W)(U:W*W⁻¹=1)
    (v:J→ℂ):
    packetRead v P v=packetRead (W⁻¹*ᵥv) (star W*W*P₀) (W⁻¹*ᵥv):=by
  have E:=actual_frame_pair W P (W⁻¹*ᵥv) (W⁻¹*ᵥv)
  rw [mulVec_mulVec,U,one_mulVec,Matrix.mul_assoc (star W) P W,←T,←Matrix.mul_assoc] at E
  exact E

#print axioms measured_frame_gram
#print axioms actual_frame_gram_pos
#print axioms actual_frame_state_bridge
#print axioms actual_direct_cluster_OPE
end AdS5CFT4.SUSY.Riesz
