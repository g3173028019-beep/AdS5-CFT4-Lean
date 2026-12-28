import AdS5CFT4.Perturbative.BETHEFiniteGPairDerivative
import AdS5CFT4.Perturbative.BETHEFiniteGUniqueBranch

/-! Actual finite-g reduced two-magnon Bethe counting Jacobian, with
total momentum fixed to zero. The physical bare phase and complete
BES pairing are differentiable; the independently measured bound
forces strictly positive Jacobian for sufficiently long length.
This is not by itself a full Gaudin norm formula. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter BES MagnonRep
open scoped Topology

theorem bare_differentiable_at {g p:ℝ}(P:|p| ≤ 1):
    DifferentiableAt ℝ (bareAngle g) p:=by
  have D:energy g p*cos (p/2)≠0:=
    mul_ne_zero (energy_pos g p).ne' (by linarith [cos_small P])
  have C: DifferentiableAt ℝ (cotRecip g) p:=by
    unfold cotRecip
    exact (by fun_prop:DifferentiableAt ℝ (fun x:ℝ=>sin (x/2)) p).div
      ((energy_differentiable g p).mul (by fun_prop)) D
  unfold bareAngle
  exact ((Real.hasDerivAt_arctan (cotRecip g p)).differentiableAt.comp p C).const_mul _

theorem scattering_differentiable {g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G):
    DifferentiableAt ℝ (scatteringAngle g) p:=by
  have R:=radius_le_one ((abs_nonneg g).trans H)
  unfold scatteringAngle
  exact (bare_differentiable_at ((pairChart_closed_bound P).trans R)).add
    ((actual_pair_derivative H P).differentiableAt.const_mul _)

theorem totalCap_nonneg (g:ℝ):0 ≤ totalCap g:=by
  have P:0 ≤ pairCap g:=tsum_nonneg (pairMajor_nonneg g)
  unfold totalCap denomCap
  positivity

theorem scattering_lip {g G:ℝ}(H:|g| ≤ G):
    LipschitzOnWith ⟨totalCap g,totalCap_nonneg g⟩ (scatteringAngle g) (pairChart G):=by
  apply LipschitzOnWith.of_dist_le_mul
  intro p P q Q
  rw [Real.dist_eq,Real.dist_eq]
  change |scatteringAngle g p-scatteringAngle g q| ≤ totalCap g*|p-q|
  exact scattering_lipschitz H (pairChart_closed_bound P) (pairChart_closed_bound Q)

theorem actual_scattering_deriv_bound {g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G):
    ‖deriv (scatteringAngle g) p‖ ≤ totalCap g:=
  norm_deriv_le_of_lipschitzOn ((pairChart_open G).mem_nhds P) (scattering_lip H)

theorem positive_reduced_gaudin {g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G)
    (L:ℕ)(K:totalCap g<(L:ℝ)):
    HasDerivAt (count g L) ((L:ℝ)-deriv (scatteringAngle g) p) p ∧
      0<(L:ℝ)-deriv (scatteringAngle g) p:=by
  constructor
  · unfold count
    convert ((hasDerivAt_id p).const_mul (L:ℝ)).sub
      (scattering_differentiable H P).hasDerivAt using 1
    · funext x;rfl
    · rw [mul_one]
  · have B:=actual_scattering_deriv_bound H P
    rw [Real.norm_eq_abs] at B
    linarith [(abs_le.mp B).2]

theorem actual_root_reduced_gaudin {g G:ℝ}(H:|g| ≤ G)(L n:ℕ)
    (N:0<n)(L0:0<L)(T:4*π*(n:ℝ)/(L:ℝ)<radius G)
    (U:2*bound G ≤ (L:ℝ))(K:totalCap g<(L:ℝ)):
    ∃p∈pairChart G,root g L p ∧ count g L p=2*π*(n:ℝ) ∧
      HasDerivAt (count g L) ((L:ℝ)-deriv (scatteringAngle g) p) p ∧
      0<(L:ℝ)-deriv (scatteringAngle g) p:=by
  obtain ⟨p,P,Q,E,F,_⟩:=true_root_uniform g G H L n N L0 T.le U
  have R:=radius_pos ((abs_nonneg _).trans H)
  have A:p∈pairChart G:=⟨by linarith,Q.trans_lt T⟩
  exact ⟨p,A,F,E,positive_reduced_gaudin H A L K⟩

#print axioms positive_reduced_gaudin
#print axioms actual_root_reduced_gaudin
end AdS5CFT4.Perturbative.BetheFiniteG
