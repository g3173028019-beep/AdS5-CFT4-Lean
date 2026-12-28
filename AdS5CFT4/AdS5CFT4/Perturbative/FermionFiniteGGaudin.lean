import AdS5CFT4.Perturbative.FermionFiniteGBranch
import AdS5CFT4.Perturbative.SL2FiniteGPhysicalGaudin

/-! Actual two-root SU(1|1) graded log-Bethe Jacobian, in momentum
coordinates. It differs from both SU2 and SL2 and reduces to the
free fermion L² determinant at zero phase. The physical asymptotic
norm prescription is not proved by this Jacobian computation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep Set Filter
open scoped Topology

theorem fermion_joint_phase_relation(g:ℝ)(z:ℝ×ℝ):
    fermionAngle g z=(angleSL2 g z-pairAngle g z)/2:=by
  unfold fermionAngle angleSL2 extra
  ring

theorem fermion_joint_diff{g G p:ℝ}(H:|g|≤G)(P:p∈pairChart G)(P0:0<p):
    DifferentiableAt ℝ (fermionAngle g) (p,-p):=by
  have E:fermionAngle g=fun z=>(angleSL2 g z-pairAngle g z)/2:=by
    funext z
    exact fermion_joint_phase_relation g z
  rw [E]
  have D:DifferentiableAt ℝ (fun z=>angleSL2 g z-pairAngle g z) (p,-p):=
    (angleSL2_diff H P P0).sub (pairAngle_differentiable H P P0)
  have F := D.const_mul (1/2:ℝ)
  convert F using 1
  funext z
  ring

theorem fermion_pair_direction{g G p:ℝ}(H:|g|≤G)(P:p∈pairChart G)(P0:0<p):
    fderiv ℝ (fermionAngle g) (p,-p) (1,-1)=deriv (fermionPairAngle g) p:=by
  have T:HasDerivAt (fun x:ℝ=>(x,-x)) (1,-1) p:=(hasDerivAt_id p).prodMk (hasDerivAt_id p).neg
  have D:=(fermion_joint_diff H P P0).hasFDerivAt.comp_hasDerivAt_of_eq p T rfl
  have E:(fun x:ℝ=>fermionAngle g (x,-x))=fermionPairAngle g:=by
    funext x
    exact opposite_fermion_angle g x
  change HasDerivAt (fun x=>fermionAngle g (x,-x)) (fderiv ℝ (fermionAngle g) (p,-p) (1,-1)) p at D
  rw [E] at D
  exact D.deriv.symm

theorem fermion_pair_lipschitzOn{g G:ℝ}(H:|g|≤G):
    LipschitzOnWith ⟨fermionCap g,fermionCap_nonneg g⟩ (fermionPairAngle g) (pairChart G):=by
  apply LipschitzOnWith.of_dist_le_mul
  intro p P q Q
  rw [Real.dist_eq,Real.dist_eq]
  change |fermionPairAngle g p-fermionPairAngle g q|≤fermionCap g*|p-q|
  exact fermion_pair_lip H (pairChart_closed_bound P) (pairChart_closed_bound Q)

theorem fermion_positive_reduced{g G p:ℝ}(H:|g|≤G)(P:p∈pairChart G)
    (L:ℕ)(K:fermionCap g<(L:ℝ)):0<(L:ℝ)+deriv (fermionPairAngle g) p:=by
  have D:=norm_deriv_le_of_lipschitzOn ((pairChart_open G).mem_nhds P) (fermion_pair_lipschitzOn H)
  rw [Real.norm_eq_abs] at D
  change |deriv (fermionPairAngle g) p|≤fermionCap g at D
  linarith [(abs_le.mp D).1]

def countsF(g:ℝ)(L:ℕ)(z:ℝ×ℝ):ℝ×ℝ:=
  ((L:ℝ)*z.1+fermionAngle g z,(L:ℝ)*z.2-fermionAngle g z)

theorem actual_fermion_Gaudin{g G p:ℝ}(H:|g|≤G)(P:p∈pairChart G)(P0:0<p)
    (L:ℕ)(K:fermionCap g<(L:ℝ)):
    DifferentiableAt ℝ (countsF g L) (p,-p) ∧
    (jacobianMatrix (fderiv ℝ (countsF g L) (p,-p))).det=
      (L:ℝ)*((L:ℝ)+deriv (fermionPairAngle g) p) ∧
    0<(jacobianMatrix (fderiv ℝ (countsF g L) (p,-p))).det:=by
  let d:=fderiv ℝ (fermionAngle g) (p,-p)
  have D:HasFDerivAt (fermionAngle g) d (p,-p):=(fermion_joint_diff H P P0).hasFDerivAt
  have A:=(((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=(p,-p))).const_mul (L:ℝ)).add D
  have B:=(((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=(p,-p))).const_mul (L:ℝ)).sub D
  have F:HasFDerivAt (countsF g L) _ (p,-p):=A.prodMk B
  have J:(jacobianMatrix (fderiv ℝ (countsF g L) (p,-p))).det=
      (L:ℝ)*((L:ℝ)+deriv (fermionPairAngle g) p):=by
    rw [F.fderiv]
    have E:d (1,-1)=d (1,0)-d (0,1):=by rw [←map_sub];congr 1 <;> norm_num
    rw [←fermion_pair_direction H P P0]
    change _=(L:ℝ)*((L:ℝ)+d (1,-1))
    rw [E]
    simp [jacobianMatrix,Matrix.det_fin_two]
    ring
  refine ⟨F.differentiableAt,J,?_⟩
  rw [J]
  exact mul_pos (by have U:=fermionCap_nonneg g;linarith) (fermion_positive_reduced H P L K)

#print axioms actual_fermion_Gaudin
end AdS5CFT4.Perturbative.BetheFiniteG
