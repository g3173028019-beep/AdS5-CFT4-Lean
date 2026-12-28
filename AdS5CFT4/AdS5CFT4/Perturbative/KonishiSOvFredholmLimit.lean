import AdS5CFT4.Perturbative.KonishiSOvFredholmMinor

/-! The finite physical cutoff determinant tends to the actual
absolutely convergent principal-minor series under the stated
geometric tail hypothesis. No determinant of the non-summable
original triangular vacuum is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Finset Matrix Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem row_cutoff_entry_L1(H:InfiniteMatrix){r B:ℝ}(R:0≤r)(R1:r<1)(B0:0≤B)
    (P:∀i j,‖H i j‖≤B*r^(i+j)):
    Tendsto (fun N:ℕ=>∑' ij:ℕ×ℕ,‖finiteRows H N ij.1 ij.2-infiniteRows H ij.1 ij.2‖) atTop (𝓝 0):=by
  have E:∀ij:ℕ×ℕ,Tendsto (fun N:ℕ=>‖finiteRows H N ij.1 ij.2-infiniteRows H ij.1 ij.2‖) atTop (𝓝 0):=by
    intro ij
    apply tendsto_const_nhds.congr'
    filter_upwards [row_cutoff_pointwise H ij.1 ij.2] with N T
    rw [T,sub_self,norm_zero]
  have T:=tendsto_tsum_of_dominated_convergence (geometric_grid_summable R R1 (2*B*(1+r))) E
    (Filter.Eventually.of_forall (fun N ij=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans
        ((add_le_add (finite_row_envelope H R R1 B0 P N _ _) (infinite_row_envelope H R R1 B0 P _ _)).trans_eq (by ring))))
  simpa using T

abbrev mappedSubset{N:ℕ}(s:Finset (Fin N)):Finset ℕ:=s.map Fin.valEmbedding

theorem mappedSubset_mem{N:ℕ}(s:Finset (Fin N)):
    mappedSubset s∈(range N).powerset:=by
  apply mem_powerset.mpr
  intro i I
  rcases mem_map.mp I with ⟨j,J,rfl⟩
  exact mem_range.mpr j.isLt

theorem mappedSubset_surj{N:ℕ}{s:Finset ℕ}(S:s∈(range N).powerset):
    ∃t:Finset (Fin N),mappedSubset t=s:=by
  refine ⟨univ.filter (fun i:Fin N=>i.val∈s),?_⟩
  ext i
  constructor
  · intro I;rcases mem_map.mp I with ⟨j,J,rfl⟩
    exact (mem_filter.mp J).2
  · intro I
    have J:i<N:=mem_range.mp (mem_powerset.mp S I)
    exact mem_map.mpr ⟨⟨i,J⟩,by simp [I],rfl⟩

theorem finite_minor_compat(H:InfiniteMatrix)(N:ℕ)(s:Finset (Fin N)):
    ((rowDifference (R:=ℂ) N * finiteH H N).submatrix (Subtype.val:s→Fin N) Subtype.val).det =
      principalMinor (finiteRows H N) (mappedSubset s):=by
  let e:s ≃ ↥(mappedSubset s):=s.equivMap (Fin.valEmbedding (n:=N))
  have E:((rowDifference (R:=ℂ) N * finiteH H N).submatrix
      (Subtype.val:s→Fin N) Subtype.val) =
      (Matrix.of (fun i j:mappedSubset s=>finiteRows H N i.val j.val)).submatrix e e:=by
    ext i j
    simp [e,finiteRows,Finset.equivMap, i.val.isLt,j.val.isLt]
  rw [E]
  exact Matrix.det_submatrix_equiv_self e _

theorem finite_cutoff_expansion(H:InfiniteMatrix)(N:ℕ):
    (vacuum (R:=ℂ) N + finiteH H N).det =
      ∑'s:Finset ℕ,principalMinor (finiteRows H N) s:=by
  classical
  rw [physical_finite_cutoff,determinant_one_plus_minors]
  rw [tsum_eq_sum (s:=(range N).powerset)]
  · apply sum_bij (fun s _=>mappedSubset s)
    · intro s S;exact mappedSubset_mem s
    · intro s S t T E;exact map_injective Fin.valEmbedding E
    · intro s S;rcases mappedSubset_surj S with ⟨t,E⟩;exact ⟨t,mem_univ _,E⟩
    · intro s S;exact finite_minor_compat H N s
  · intro s S
    have E:∃ i∈s,¬i∈range N:=by
      by_contra F
      apply S;apply mem_powerset.mpr
      intro i I;by_contra J;exact F ⟨i,I,J⟩
    rcases E with ⟨i,I,J⟩
    apply Matrix.det_eq_zero_of_row_eq_zero (⟨i,I⟩:s)
    intro j
    change finiteRows H N i j.val=0
    simp [finiteRows_actual,show ¬i<N by simpa using J]

theorem minor_cutoff_eventually(H:InfiniteMatrix)(s:Finset ℕ):
    ∀ᶠ N:ℕ in atTop,principalMinor (finiteRows H N) s=principalMinor (infiniteRows H) s:=by
  filter_upwards [eventually_gt_atTop (s.sup id+1)] with N T
  unfold principalMinor
  congr 1
  ext i j
  have I : i.val ≤ s.sup id := Finset.le_sup (f:=id) i.prop
  have J : j.val ≤ s.sup id := Finset.le_sup (f:=id) j.prop
  change finiteRows H N i.val j.val=infiniteRows H i.val j.val
  simp [finiteRows_actual,infiniteRows,show i.val<N by omega,show j.val<N by omega,show i.val+1<N by omega]

theorem actual_bottom_fredholm(H:InfiniteMatrix){r B:ℝ}(R:0≤r)(R1:r<1)(B0:0≤B)
    (P:∀i j,‖H i j‖≤B*r^(i+j)):
    Summable (fun s:Finset ℕ=>‖principalMinor (infiniteRows H) s‖) ∧
    Tendsto (fun N:ℕ=>(vacuum (R:=ℂ) N+finiteH H N).det) atTop
      (𝓝 (∑'s:Finset ℕ,principalMinor (infiniteRows H) s)):=by
  have C:0≤B*(1+r):=by positivity
  refine ⟨geometric_minors_summable _ R R1 C (infinite_row_envelope H R R1 B0 P),?_⟩
  have D:0≤B*(1+r)/(1-r):=div_nonneg C (by linarith)
  have S:=summable_finsetProd_of_summable_nonneg (fun i:ℕ=>mul_nonneg D (pow_nonneg R i))
    ((summable_geometric_of_lt_one R R1).mul_left (B*(1+r)/(1-r)))
  have L:∀s:Finset ℕ,Tendsto (fun N:ℕ=>principalMinor (finiteRows H N) s) atTop
      (𝓝 (principalMinor (infiniteRows H) s)):=fun s=>tendsto_const_nhds.congr' ((minor_cutoff_eventually H s).mono (fun N E=>E.symm))
  have F:=tendsto_tsum_of_dominated_convergence S L (Eventually.of_forall (fun N s=>
    geometric_minor_bound _ R R1 C (finite_row_envelope H R R1 B0 P N) s))
  exact F.congr' (Eventually.of_forall (fun N=>(finite_cutoff_expansion H N).symm))

#print axioms row_cutoff_entry_L1
#print axioms actual_bottom_fredholm
end AdS5CFT4.Perturbative.KonishiSOv
