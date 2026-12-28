import AdS5CFT4.Perturbative.BETHEFiniteGJointDerivative
import AdS5CFT4.Perturbative.BETHEFiniteGReducedGaudin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Genuine 2×2 Gaudin Jacobian of the selected finite-coupling
asymptotic two-magnon physical Bethe equations at (p,−p).
The logarithmic Bethe branch is spelled out, not inferred from a
formal all-loop norm conjecture. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter BES MagnonRep Complex
open scoped Topology

def pairAngle(g:ℝ)(z:ℝ×ℝ):ℝ:=
  2*Real.arctan (1/(rapidity g z.1-rapidity g z.2))+2*theta g z.1 z.2

theorem pair_angle_actual (g:ℝ)(z:ℝ×ℝ)
    (N:rapidity g z.1-rapidity g z.2≠0):
    phase (pairAngle g z)=pairFactor g z.1 z.2:=by
  unfold pairAngle pairFactor
  rw [phase_add,physical_rational_phase]
  let u:=rapidity g z.1-rapidity g z.2
  have V:(u:ℂ)≠0:=by exact_mod_cast N
  have W:(u:ℂ)-I≠0:=rational_no_pole u
  have J:1-I/(u:ℂ)≠0:=by
    intro E
    apply W
    have F:=congrArg (fun z:ℂ=>z*(u:ℂ)) E
    field_simp [V] at F
    simpa using F
  congr 1
  change (1+I*((1/u:ℝ):ℂ))/(1-I*((1/u:ℝ):ℂ))=((u:ℂ)+I)/((u:ℂ)-I)
  push_cast
  simp only [mul_one_div]
  field_simp [J,V,W] <;>ring

theorem rapidity_differentiable_at {g p:ℝ}(P:Real.sin (p/2)≠0):
    DifferentiableAt ℝ (rapidity g) p:=by
  unfold rapidity
  exact ((energy_differentiable g p).mul (by fun_prop)).div
    (by fun_prop) (mul_ne_zero (by norm_num) P)

theorem positive_rapidity {g p:ℝ}(P:0<p)(Q:p ≤ 1):0<rapidity g p:=by
  have H:0<Real.sin (p/2):=sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
  unfold rapidity
  exact div_pos (mul_pos (energy_pos _ _) (by linarith [cos_small (show |p| ≤ 1 by simpa [abs_of_pos P])])) (by positivity)

theorem opposite_angle_match {g p:ℝ}(P:0<p)(Q:p ≤ 1):
    pairAngle g (p,-p)=scatteringAngle g p:=by
  unfold pairAngle scatteringAngle bareAngle
  rw [rapidity_odd]
  congr 2
  unfold rapidity cotRecip
  have S:0<Real.sin (p/2):=sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
  have C:0<Real.cos (p/2):=by linarith [cos_small (show |p| ≤ 1 by simpa [abs_of_pos P])]
  field_simp [S.ne',C.ne',(energy_pos g p).ne'] <;>ring

theorem pairAngle_differentiable{g G p:ℝ}(H:|g| ≤ G)
    (P:p∈pairChart G)(P0:0<p):
    DifferentiableAt ℝ (pairAngle g) (p,-p):=by
  have R:=radius_le_one ((abs_nonneg g).trans H)
  have Q:p ≤ 1:=(le_abs_self _).trans ((pairChart_closed_bound P).trans R)
  have S:0<Real.sin (p/2):=sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
  have N:Real.sin (-p/2)≠0:=by rw [show -p/2= -(p/2) by ring,Real.sin_neg];exact neg_ne_zero.mpr S.ne'
  have X:((p,-p):ℝ×ℝ)∈jointChart G:=by
    refine ⟨P,?_⟩
    exact ⟨by linarith [P.2],by linarith [P.1]⟩
  have A0:DifferentiableAt ℝ (rapidity g) p:=rapidity_differentiable_at S.ne'
  have B0:DifferentiableAt ℝ (rapidity g) (-p):=rapidity_differentiable_at N
  have A:DifferentiableAt ℝ (fun z:ℝ×ℝ=>rapidity g z.1) (p,-p):=
    A0.comp (f:=fun z:ℝ×ℝ=>z.1) (g:=rapidity g) (p,-p) (differentiableAt_fst : DifferentiableAt ℝ (fun z:ℝ×ℝ=>z.1) (p,-p))
  have B:DifferentiableAt ℝ (fun z:ℝ×ℝ=>rapidity g z.2) (p,-p):=
    B0.comp (f:=fun z:ℝ×ℝ=>z.2) (g:=rapidity g) (p,-p) (differentiableAt_snd : DifferentiableAt ℝ (fun z:ℝ×ℝ=>z.2) (p,-p))
  have F:rapidity g p-rapidity g (-p)≠0:=by rw [rapidity_odd];linarith [positive_rapidity (g:=g) P0 Q]
  have C0:DifferentiableAt ℝ (fun _ : ℝ×ℝ => (1:ℝ)) (p,-p):=differentiableAt_const _
  have D0:DifferentiableAt ℝ (fun z:ℝ×ℝ=>rapidity g z.1-rapidity g z.2) (p,-p):=A.sub B
  have U:DifferentiableAt ℝ (fun z:ℝ×ℝ=>1/(rapidity g z.1-rapidity g z.2)) (p,-p):=
    by
      have E:=D0.inv (show (fun z:ℝ×ℝ=>rapidity g z.1-rapidity g z.2) (p,-p)≠0 from F)
      rw [show (fun z:ℝ×ℝ=>1/(rapidity g z.1-rapidity g z.2))=
        ((fun z:ℝ×ℝ=>rapidity g z.1-rapidity g z.2)⁻¹) by funext z;exact one_div _]
      exact E
  have Z:=(actual_joint_BES_derivative H X).differentiableAt
  unfold pairAngle
  exact ((Real.hasDerivAt_arctan _).differentiableAt.comp (p,-p) U).const_mul 2 |>.add (Z.const_mul 2)

theorem pair_direction_derivative {g G p:ℝ}(H:|g| ≤ G)
    (P:p∈pairChart G)(P0:0<p):
    fderiv ℝ (pairAngle g) (p,-p) (1,-1)=deriv (scatteringAngle g) p:=by
  have T:HasDerivAt (fun x:ℝ=>(x,-x)) (1,-1) p:=(hasDerivAt_id p).prodMk (hasDerivAt_id p).neg
  have D:=(pairAngle_differentiable H P P0).hasFDerivAt.comp_hasDerivAt_of_eq p T rfl
  have E: (fun x:ℝ=>pairAngle g (x,-x)) =ᶠ[𝓝 p] scatteringAngle g:=by
    have R:=radius_le_one ((abs_nonneg g).trans H)
    have Q:p<BetheFiniteG.radius G:=P.2
    filter_upwards [Ioo_mem_nhds P0 Q] with x X
    exact opposite_angle_match X.1 (X.2.le.trans R)
  have J:=D.congr_of_eventuallyEq E.symm
  exact J.deriv.symm

def twoCounts(g:ℝ)(L:ℕ)(z:ℝ×ℝ):ℝ×ℝ:=
  ((L:ℝ)*z.1-pairAngle g z,(L:ℝ)*z.2+pairAngle g z)

def jacobianMatrix (D:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)):Matrix (Fin 2) (Fin 2) ℝ:=
  !![(D (1,0)).1,(D (0,1)).1;(D (1,0)).2,(D (0,1)).2]

theorem actual_positive_gaudin {g G p:ℝ}(H:|g| ≤ G)
    (P:p∈pairChart G)(P0:0<p)(L:ℕ)(K:totalCap g<(L:ℝ)):
    DifferentiableAt ℝ (twoCounts g L) (p,-p) ∧
    (jacobianMatrix (fderiv ℝ (twoCounts g L) (p,-p))).det=
      (L:ℝ)*((L:ℝ)-deriv (scatteringAngle g) p) ∧
    0<(jacobianMatrix (fderiv ℝ (twoCounts g L) (p,-p))).det:=by
  let d:=fderiv ℝ (pairAngle g) (p,-p)
  have D:HasFDerivAt (pairAngle g) d (p,-p):=(pairAngle_differentiable H P P0).hasFDerivAt
  have A:=(((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=(p,-p))).const_mul (L:ℝ)).sub D
  have B:=(((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=(p,-p))).const_mul (L:ℝ)).add D
  have F:HasFDerivAt (twoCounts g L) _ (p,-p):=A.prodMk B
  have J:(jacobianMatrix (fderiv ℝ (twoCounts g L) (p,-p))).det=
      (L:ℝ)*((L:ℝ)-deriv (scatteringAngle g) p):=by
    rw [F.fderiv]
    have E:d (1,-1)=d (1,0)-d (0,1):=by rw [←map_sub];congr 1 <;> norm_num
    rw [←pair_direction_derivative H P P0]
    change _=(L:ℝ)*((L:ℝ)-d (1,-1))
    rw [E]
    simp [jacobianMatrix,Matrix.det_fin_two]
    ring
  refine ⟨F.differentiableAt,J,?_⟩
  rw [J]
  exact mul_pos (by have U:=totalCap_nonneg g;linarith) (positive_reduced_gaudin H P L K).2

#print axioms actual_positive_gaudin
end AdS5CFT4.Perturbative.BetheFiniteG
