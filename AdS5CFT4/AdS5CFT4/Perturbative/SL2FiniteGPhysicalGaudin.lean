import AdS5CFT4.Perturbative.SL2FiniteGPhaseLipschitz

/-! The SL(2) Gaudin count in BKV Eq.(32) is Lp+arg(h/h_rev),
in particular its weak-coupling two-root phase has the noncompact
sign. Actual full joint differentiability including the spectral Z
ratio and the actual all-charge BES dressing, not SU(2) substitution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter BES MagnonRep Complex
open scoped Topology

theorem opposite_chart {G p:ℝ}(P:p∈pairChart G):((p,-p):ℝ×ℝ)∈jointChart G:=
  ⟨P,⟨by linarith [P.2],by linarith [P.1]⟩⟩

theorem extra_differentiable {g G:ℝ}{z:ℝ×ℝ}(H:|g| ≤ G)(P:z∈jointChart G):
    DifferentiableAt ℝ (extra g) z:=by
  have A:Differentiable ℝ (fun t:ℝ×ℝ=>amplitude g t.1):=(amplitude_differentiable g).comp differentiable_fst
  have B:Differentiable ℝ (fun t:ℝ×ℝ=>amplitude g t.2):=(amplitude_differentiable g).comp differentiable_snd
  have C:Differentiable ℝ (fun t:ℝ×ℝ=>Real.cos ((t.1-t.2)/2)):=by fun_prop
  have D:Differentiable ℝ (fun t:ℝ×ℝ=>Real.sin ((t.1-t.2)/2)):=by fun_prop
  have U:DifferentiableAt ℝ (Wr g) z:=((differentiable_const (c:=(1:ℝ)) : Differentiable ℝ (fun _ : ℝ×ℝ => (1:ℝ))).sub ((A.mul B).mul C)).differentiableAt
  have V:DifferentiableAt ℝ (Wi g) z:=(((A.mul B).mul D).neg).differentiableAt
  have I:=U.inv (show Wr g z≠0 by linarith [Wr_bound H P])
  have J:DifferentiableAt ℝ (fun t:ℝ×ℝ=>Wi g t/Wr g t) z:=by
    rw [show (fun t:ℝ×ℝ=>Wi g t/Wr g t)=Wi g*(Wr g)⁻¹ by funext t;exact div_eq_mul_inv _ _]
    exact V.mul I
  unfold extra
  exact ((Real.hasDerivAt_arctan _).differentiableAt.comp z J).const_mul _

theorem angleSL2_diff {g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G)(P0:0<p):
    DifferentiableAt ℝ (angleSL2 g) (p,-p):=by
  have T:((p,-p):ℝ×ℝ)∈jointChart G:=opposite_chart P
  have E:=(actual_joint_BES_derivative H T).differentiableAt
  unfold angleSL2
  exact ((pairAngle_differentiable H P P0).sub (E.const_mul 4)).add (extra_differentiable H T)

theorem SL2_pair_direction {g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G)(P0:0<p):
    fderiv ℝ (angleSL2 g) (p,-p) (1,-1)=deriv (anglePairSL2 g) p:=by
  have T:HasDerivAt (fun x:ℝ=>(x,-x)) (1,-1) p:=(hasDerivAt_id p).prodMk (hasDerivAt_id p).neg
  have D:=(angleSL2_diff H P P0).hasFDerivAt.comp_hasDerivAt_of_eq p T rfl
  have E: (fun x:ℝ=>angleSL2 g (x,-x))=ᶠ[𝓝 p] anglePairSL2 g:=by
    have R:=radius_le_one ((abs_nonneg g).trans H)
    have Q:p<radius G:=P.2
    filter_upwards [Ioo_mem_nhds P0 Q] with x X
    exact opposite_SL2 X.1 (X.2.le.trans R)
  exact (D.congr_of_eventuallyEq E.symm).deriv.symm

theorem SL2_lipschitzOn {g G:ℝ}(H:|g| ≤ G):
    LipschitzOnWith ⟨capSL2 g,capSL2_nonneg g⟩ (anglePairSL2 g) (pairChart G):=by
  apply LipschitzOnWith.of_dist_le_mul
  intro p P q Q
  rw [Real.dist_eq,Real.dist_eq]
  change |anglePairSL2 g p-anglePairSL2 g q| ≤ capSL2 g*|p-q|
  exact anglePairSL2_lip H (pairChart_closed_bound P) (pairChart_closed_bound Q)

theorem SL2_positive_reduced {g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G)
    (L:ℕ)(K:capSL2 g < (L:ℝ)):0 < (L:ℝ)+deriv (anglePairSL2 g) p:=by
  have D:=norm_deriv_le_of_lipschitzOn ((pairChart_open G).mem_nhds P) (SL2_lipschitzOn H)
  rw [Real.norm_eq_abs] at D
  change |deriv (anglePairSL2 g) p| ≤ capSL2 g at D
  linarith [(abs_le.mp D).1]

def countsSL2(g:ℝ)(L:ℕ)(z:ℝ×ℝ):ℝ×ℝ:=((L:ℝ)*z.1+angleSL2 g z,(L:ℝ)*z.2-angleSL2 g z)

theorem SL2_positive_Gaudin {g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G)(P0:0<p)(L:ℕ)(K:capSL2 g<(L:ℝ)):
    DifferentiableAt ℝ (countsSL2 g L) (p,-p) ∧
    (jacobianMatrix (fderiv ℝ (countsSL2 g L) (p,-p))).det=
      (L:ℝ)*((L:ℝ)+deriv (anglePairSL2 g) p) ∧
    0<(jacobianMatrix (fderiv ℝ (countsSL2 g L) (p,-p))).det:=by
  let d:=fderiv ℝ (angleSL2 g) (p,-p)
  have D:HasFDerivAt (angleSL2 g) d (p,-p):=(angleSL2_diff H P P0).hasFDerivAt
  have A:=(((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=(p,-p))).const_mul (L:ℝ)).add D
  have B:=(((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=(p,-p))).const_mul (L:ℝ)).sub D
  have F:HasFDerivAt (countsSL2 g L) _ (p,-p):=A.prodMk B
  have J:(jacobianMatrix (fderiv ℝ (countsSL2 g L) (p,-p))).det=
      (L:ℝ)*((L:ℝ)+deriv (anglePairSL2 g) p):=by
    rw [F.fderiv]
    have E:d (1,-1)=d (1,0)-d (0,1):=by rw [←map_sub];congr 1 <;> norm_num
    rw [←SL2_pair_direction H P P0]
    change _=(L:ℝ)*((L:ℝ)+d (1,-1))
    rw [E]
    simp [jacobianMatrix,Matrix.det_fin_two]
    ring
  refine ⟨F.differentiableAt,J,?_⟩
  rw [J]
  exact mul_pos (by have U:=capSL2_nonneg g;linarith) (SL2_positive_reduced H P L K)

#print axioms SL2_positive_Gaudin
end AdS5CFT4.Perturbative.BetheFiniteG
