import AdS5CFT4.SUSY.RieszMatrixContour
import Mathlib.LinearAlgebra.Matrix.Rank
/-! The contour operator really is the orthogonal spectral projector:
idempotence, self-adjointness, actual rank and the basis-independent
total OPE weight of a selected cluster including exact degeneracies. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Set Metric
open scoped Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

lemma indicator_sq(c w:ℂ)(r:ℝ):indicator c w r*indicator c w r=indicator c w r:=by
  unfold indicator
  split_ifs <;> simp

lemma indicator_star(c w:ℂ)(r:ℝ):star (indicator c w r)=indicator c w r:=by
  unfold indicator
  split_ifs <;> simp

lemma rotate_star{H:Mat J}(h:H.IsHermitian)(A:Mat J):rotate h (star A)=star (rotate h A):=by
  unfold rotate
  rw [star_mul,star_mul,star_star]
  noncomm_ring

theorem actual_idempotent{H:Mat J}(h:H.IsHermitian)(c:ℂ)(r:ℝ)(hr:0<r)
    (G:∀i,(h.eigenvalues i:ℂ)∉sphere c r):
    projector H c r*projector H c r=projector H c r:=by
  apply rotate_injective h
  rw [rotate_mul,actual_projection_entries h c r hr G,diagonal_mul_diagonal]
  congr 1
  funext i
  exact indicator_sq _ _ _

theorem actual_selfadjoint{H:Mat J}(h:H.IsHermitian)(c:ℂ)(r:ℝ)(hr:0<r)
    (G:∀i,(h.eigenvalues i:ℂ)∉sphere c r):
    (projector H c r).IsHermitian:=by
  change star (projector H c r)=projector H c r
  apply rotate_injective h
  rw [rotate_star,actual_projection_entries h c r hr G]
  ext i j
  by_cases E:i=j
  · subst j
    simp [Matrix.star_apply,indicator_star]
  · simp [Matrix.star_apply,Matrix.diagonal_apply,E,Ne.symm E]

lemma frame_det{H:Mat J}(h:H.IsHermitian): (frame h).det≠0 ∧ (star (frame h)).det≠0:=by
  have W: (star (frame h)).det*(frame h).det=1:=by
    rw [←det_mul,frame_left,det_one]
  exact ⟨fun E=>by simp [E] at W,fun E=>by simp [E] at W⟩

lemma rotate_rank{H:Mat J}(h:H.IsHermitian)(A:Mat J):(rotate h A).rank=A.rank:=by
  unfold rotate
  rw [rank_mul_eq_left_of_det_ne_zero _ _ (frame_det h).1,
    rank_mul_eq_right_of_det_ne_zero _ _ (frame_det h).2]

lemma rotate_trace{H:Mat J}(h:H.IsHermitian)(A:Mat J):(rotate h A).trace=A.trace:=by
  unfold rotate
  rw [trace_mul_comm,←mul_assoc,frame_right,one_mul]

theorem actual_rank{H:Mat J}(h:H.IsHermitian)(c:ℂ)(r:ℝ)(hr:0<r)
    (G:∀i,(h.eigenvalues i:ℂ)∉sphere c r):
    (projector H c r).rank=Fintype.card {i:J // (indicator c (h.eigenvalues i) r)≠0}:=by
  rw [←rotate_rank h (projector H c r),actual_projection_entries h c r hr G,rank_diagonal]

theorem actual_rank_trace{H:Mat J}(h:H.IsHermitian)(c:ℂ)(r:ℝ)(hr:0<r)
    (G:∀i,(h.eigenvalues i:ℂ)∉sphere c r):
    ((projector H c r).rank:ℂ)=(projector H c r).trace:=by
  rw [actual_rank h c r hr G,←rotate_trace h,actual_projection_entries h c r hr G,
    trace_diagonal,Fintype.card_subtype]
  rw [←Finset.sum_const_zero (s:=Finset.univ.filter fun i:J=>indicator c (h.eigenvalues i) r=0)]
  classical
  simp only [Finset.card_eq_sum_ones,Nat.cast_sum,Nat.cast_one]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold indicator
  split_ifs <;> simp_all

def weight(H:Mat J)(c:ℂ)(r:ℝ)(v:J→ℂ):ℂ:=
  star v ⬝ᵥ (projector H c r *ᵥ v)

lemma actual_rotate_pair{H:Mat J}(h:H.IsHermitian)(A:Mat J)(v:J→ℂ):
    star (star (frame h)*ᵥv) ⬝ᵥ (rotate h A *ᵥ (star (frame h)*ᵥv))=
      star v ⬝ᵥ (A *ᵥ v):=by
  have E:rotate h A *ᵥ (star (frame h)*ᵥv)=star (frame h)*ᵥ (A*ᵥv):=by
    unfold rotate
    rw [mulVec_mulVec,Matrix.mul_assoc,frame_right,mul_one,←mulVec_mulVec]
  rw [E,star_mulVec,←dotProduct_mulVec,star_eq_conjTranspose,conjTranspose_conjTranspose,
    mulVec_mulVec]
  have W:frame h*(frame h)ᴴ=1:=frame_right h
  rw [W,one_mulVec]

theorem actual_cluster_OPE{H:Mat J}(h:H.IsHermitian)(c:ℂ)(r:ℝ)(hr:0<r)
    (G:∀i,(h.eigenvalues i:ℂ)∉sphere c r)(v:J→ℂ):
    weight H c r v=∑i,indicator c (h.eigenvalues i) r*
      (‖(star (frame h)*ᵥv) i‖^2:ℝ):=by
  unfold weight
  rw [←actual_rotate_pair h (projector H c r) v,actual_projection_entries h c r hr G]
  simp only [dotProduct,mulVec_diagonal,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_assoc,mul_comm (star _),mul_assoc]
  congr 1
  rw [mul_comm,Complex.ofReal_pow]
  exact Complex.mul_conj' _

#print axioms actual_idempotent
#print axioms actual_selfadjoint
#print axioms actual_rank_trace
#print axioms actual_cluster_OPE
end AdS5CFT4.SUSY.Riesz
