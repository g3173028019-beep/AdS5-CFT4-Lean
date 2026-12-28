import AdS5CFT4.SUSY.BPSClusterGapAlgebra
/-! A finite physical BPS gap admits an actual isolated contour enclosing
exactly its zero energies, not a manually chosen packet of putative null
states. Every true operator commuting with the gap also commutes with
this contour projection, even in a degenerate eigenspace. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

theorem actual_commuting_projection{H:Mat J}(h:H.IsHermitian)(A:Mat J)(C:A*H=H*A)
    (c:ℂ)(r:ℝ)(hr:0<r)(G:contourFree H c r):
    A*projector H c r=projector H c r*A:=by
  have E:=congrArg (rotate h) C
  rw [rotate_mul,rotate_mul,rotate_H] at E
  apply rotate_injective h
  rw [rotate_mul,rotate_mul,actual_projection_entries h c r hr ((physical_contour_free_iff h c r).mp G)]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  have F:=congrFun (congrFun E i) j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at F
  by_cases N:(h.eigenvalues i:ℂ)=(h.eigenvalues j:ℂ)
  · rw [N,mul_comm]
  · have Z:rotate h A i j=0:=by
      apply (mul_eq_zero.mp (show rotate h A i j*((h.eigenvalues i:ℂ)-(h.eigenvalues j:ℂ))=0 by linear_combination -F)).resolve_right
      exact sub_ne_zero.mpr N
    simp [Z]

lemma finite_nonzero_radius (e : J → ℝ) : ∃ r : ℝ, 0 < r ∧ (∀ i, e i ≠ 0 → r < abs (e i)) := by
  classical
  let s:Finset ℝ:=insert 1 (Finset.univ.image (fun i:J=>if e i=0 then 1 else |e i|))
  have N:s.Nonempty:=Finset.insert_nonempty _ _
  have P:∀x∈s,0<x:=by
    intro x hx
    rcases Finset.mem_insert.mp hx with H|H
    · rw [H];norm_num
    · obtain ⟨i,_,E⟩:=Finset.mem_image.mp H
      rw [←E]
      split_ifs with Z
      · norm_num
      · exact abs_pos.mpr Z
  let m:=s.min' N
  have M:0<m:=P m (Finset.min'_mem s N)
  refine ⟨m/2,by positivity,?_⟩
  intro i hi
  have A:|e i|∈s:=by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,if_neg hi⟩
  have B:=Finset.min'_le s _ A
  change m≤|e i| at B
  linarith

theorem actual_zero_cluster{H:Mat J}(h:H.IsHermitian):
    ∃r:ℝ,0<r ∧ contourFree H 0 r ∧
      (∀i,indicator 0 (h.eigenvalues i) r=if h.eigenvalues i=0 then 1 else 0) ∧
      H*projector H 0 r=0:=by
  obtain ⟨r,hr,E⟩:=finite_nonzero_radius h.eigenvalues
  have G:∀i,(h.eigenvalues i:ℂ)∉sphere 0 r:=by
    intro i F
    rw [mem_sphere,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] at F
    by_cases N:h.eigenvalues i=0
    · rw [N,abs_zero] at F;linarith
    · linarith [E i N]
  have I:∀i,indicator 0 (h.eigenvalues i) r=if h.eigenvalues i=0 then 1 else 0:=by
    intro i
    unfold indicator
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    split_ifs with W N N
    · rfl
    · exact False.elim ((not_lt_of_ge (le_of_lt (E i N))) W)
    · rw [N,abs_zero] at W
      exact False.elim (W hr)
    · rfl
  refine ⟨r,hr,physical_circle_free h 0 r G,I,?_⟩
  apply rotate_injective h
  rw [rotate_mul,rotate_H,actual_projection_entries h 0 r hr G,diagonal_mul_diagonal]
  have Z:rotate h (0:Mat J)=0:=by simp [rotate]
  rw [Z]
  ext i j
  by_cases A:i=j
  · subst j
    rw [diagonal_apply_eq,I]
    split_ifs with B <;> simp [B]
  · simp [diagonal_apply,A]

#print axioms actual_commuting_projection
#print axioms finite_nonzero_radius
#print axioms actual_zero_cluster
end AdS5CFT4.SUSY.Riesz
