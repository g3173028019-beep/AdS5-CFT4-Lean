import AdS5CFT4.Perturbative.KonishiSOvPhysicalCutoff

/-! Exact single-corner dependence of the actual SoV bottom
determinant, including its original triangular vacuum and finite
terminal-row prescription. Prove the identity at every finite
cutoff and pass through the already measured Fredholm limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Matrix Filter Finset
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def cornerShift(H:InfiniteMatrix)(c:ℂ)(i j:ℕ):ℂ:=
  H i j+(if i=0 ∧ j=0 then c else 0)
def tailMatrix(H:InfiniteMatrix)(i j:ℕ):ℂ:=H (i+1) (j+1)
def physicalFinite(H:InfiniteMatrix)(N:ℕ):Matrix (Fin N) (Fin N) ℂ:=vacuum N+finiteH H N

theorem physicalFinite_tail(H:InfiniteMatrix)(N:ℕ):
    (physicalFinite H (N+1)).submatrix Fin.succ Fin.succ=physicalFinite (tailMatrix H) N:=by
  ext i j
  simp [physicalFinite,vacuum,finiteH,tailMatrix,Fin.succ_le_succ_iff]

theorem finite_corner_affine(H:InfiniteMatrix)(c:ℂ)(N:ℕ):
    (physicalFinite (cornerShift H c) (N+1)).det=
      (physicalFinite H (N+1)).det+c*(physicalFinite (tailMatrix H) N).det:=by
  let M:=physicalFinite H (N+1)
  let A:=physicalFinite (cornerShift H c) (N+1)
  have S:∀j:Fin (N+1),A.submatrix Fin.succ j.succAbove=M.submatrix Fin.succ j.succAbove:=by
    intro j;ext i k
    simp [A,M,physicalFinite,cornerShift,finiteH,Fin.succ_ne_zero]
  have U:∀j:Fin N,A 0 j.succ=M 0 j.succ:=by
    intro j;simp [A,M,physicalFinite,cornerShift,finiteH,Fin.succ_ne_zero]
  have C:A 0 0=M 0 0+c:=by simp [A,M,physicalFinite,cornerShift,finiteH];ring
  change A.det=M.det+c*(physicalFinite (tailMatrix H) N).det
  rw [Matrix.det_succ_row_zero A,Matrix.det_succ_row_zero M,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp_rw [S,U]
  simp only [Fin.val_zero,pow_zero,one_mul,C,Fin.succAbove_zero]
  rw [physicalFinite_tail H N]
  ring

theorem corner_shift_bound(H:InfiniteMatrix)(c:ℂ){r B:ℝ}(R:0≤r)(B0:0≤B)
    (P:∀i j,‖H i j‖≤B*r^(i+j))(i j:ℕ):
    ‖cornerShift H c i j‖≤(B+‖c‖)*r^(i+j):=by
  unfold cornerShift
  by_cases I:i=0 ∧ j=0
  · obtain ⟨rfl,rfl⟩:=I
    have T:‖H 0 0‖≤B:=by simpa using P 0 0
    simpa using (norm_add_le (H 0 0) c).trans (add_le_add T (le_refl ‖c‖))
  · rw [if_neg I,add_zero]
    exact (P _ _).trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg c]) (pow_nonneg R _))

theorem tail_bound(H:InfiniteMatrix){r B:ℝ}(R:0≤r)(R1:r<1)(B0:0≤B)
    (P:∀i j,‖H i j‖≤B*r^(i+j))(i j:ℕ):
    ‖tailMatrix H i j‖≤B*r^(i+j):=by
  unfold tailMatrix
  exact (P _ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one R R1.le (by omega)) B0)

theorem actual_corner_fredholm_affine(H:InfiniteMatrix)(c:ℂ){r B:ℝ}(R:0≤r)(R1:r<1)(B0:0≤B)
    (P:∀i j,‖H i j‖≤B*r^(i+j)):
    physicalBottomLimit (cornerShift H c)=physicalBottomLimit H+c*physicalBottomLimit (tailMatrix H):=by
  have A: Tendsto (fun N:ℕ=>(physicalFinite (cornerShift H c) N).det) atTop (𝓝 (physicalBottomLimit (cornerShift H c))):=
    (actual_bottom_fredholm _ R R1 (add_nonneg B0 (norm_nonneg _)) (corner_shift_bound H c R B0 P)).2
  have C: Tendsto (fun N:ℕ=>(physicalFinite H N).det) atTop (𝓝 (physicalBottomLimit H)):=
    (actual_bottom_fredholm _ R R1 B0 P).2
  have D: Tendsto (fun N:ℕ=>(physicalFinite (tailMatrix H) N).det) atTop (𝓝 (physicalBottomLimit (tailMatrix H))):=
    (actual_bottom_fredholm _ R R1 B0 (tail_bound H R R1 B0 P)).2
  have E:= (C.comp (tendsto_add_atTop_nat 1)).add (D.const_mul c)
  exact tendsto_nhds_unique (A.comp (tendsto_add_atTop_nat 1)) (E.congr (fun N=>(finite_corner_affine H c N).symm))

#print axioms finite_corner_affine
#print axioms actual_corner_fredholm_affine
end AdS5CFT4.Perturbative.KonishiSOv
