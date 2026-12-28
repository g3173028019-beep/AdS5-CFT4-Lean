import AdS5CFT4.Perturbative.SL2KonishiOneLoopGaudin

/-! Joint actual two-rapidity derivative of the source first-order
SL(2) logarithmic count. This verifies the factorized determinant
used by the selected OPE jet, without assuming a separate Gaudin
coefficient or a frozen second rapidity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2TreeHexagon
open Real BetheFiniteG

def weakJointDelta(x:ℝ)(z:ℝ×ℝ):ℝ:=deltaTree z+x*SCoef z.1 z.2
def weakJointCount(x:ℝ)(z:ℝ×ℝ):ℝ×ℝ:=(2*weakP x z.1+weakJointDelta x z,2*weakP x z.2-weakJointDelta x z)

theorem weakJoint_delta_diff(x:ℝ)(z:ℝ×ℝ)(N:z.1-z.2≠0):DifferentiableAt ℝ (weakJointDelta x) z:=by
  have A:Differentiable ℝ (fun z:ℝ×ℝ=>den z.1):=by unfold den;fun_prop
  have B:Differentiable ℝ (fun z:ℝ×ℝ=>den z.2):=by unfold den;fun_prop
  have F:DifferentiableAt ℝ (fun z:ℝ×ℝ=>den z.1*den z.2) z:=(A.mul B).differentiableAt
  have U:=F.inv (mul_ne_zero (denpos z.1).ne' (denpos z.2).ne')
  have V:DifferentiableAt ℝ (fun z:ℝ×ℝ=>2*(z.1-z.2)) z:=by fun_prop
  have W:DifferentiableAt ℝ (fun z:ℝ×ℝ=>SCoef z.1 z.2) z:=by
    rw [show (fun z:ℝ×ℝ=>SCoef z.1 z.2)=(fun z:ℝ×ℝ=>2*(z.1-z.2))*(fun z:ℝ×ℝ=>den z.1*den z.2)⁻¹ by
      funext z;exact div_eq_mul_inv _ _]
    exact V.mul U
  exact (deltaTree_deriv z N).differentiableAt.add (W.const_mul x)

theorem opposite_weak_delta(x u:ℝ):weakJointDelta x (u,-u)=weakPair x u:=by
  unfold weakJointDelta weakPair deltaTree pTree
  rw [true_pair_coefficient,show u- -u=2*u by ring]
  ring

theorem weakPair_deriv(x u:ℝ)(U:u≠0):HasDerivAt (weakPair x) (tau u+2*x*P1Slope u) u:=by
  have A:HasDerivAt pTree (tau u) u:=by convert pTree_deriv u U using 1;unfold tau den;field_simp <;>ring
  exact A.add ((pCoefficient_deriv u).const_mul (2*x))

theorem pSlope_even(x u:ℝ):pSlope x (-u)=pSlope x u:=by unfold pSlope tau P1Slope den;rw [neg_sq]

theorem joint_weak_gaudin(x u:ℝ)(U:u≠0):
    (jacobianMatrix (fderiv ℝ (weakJointCount x) (u,-u))).det=
      2*pSlope x u*reducedSlope x u:=by
  let z:ℝ×ℝ:=(u,-u)
  let d:=fderiv ℝ (weakJointDelta x) z
  let a:=pSlope x u
  have N:z.1-z.2≠0:=by change u- -u≠0;intro H;apply U;linarith
  have T:HasFDerivAt (weakJointDelta x) d z:=(weakJoint_delta_diff x z N).hasFDerivAt
  have pathD:HasDerivAt (fun t:ℝ=>(t,-t)) (1,-1) u:=(hasDerivAt_id u).prodMk (hasDerivAt_id u).neg
  have J:=T.comp_hasDerivAt_of_eq u pathD rfl
  have E:d (1,-1)=tau u+2*x*P1Slope u:=by
    have F:HasDerivAt (weakPair x) (d (1,-1)) u:=J.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y=>(opposite_weak_delta x y).symm))
    exact F.unique (weakPair_deriv x u U)
  have A0:=(weakP_u_deriv x u U).hasFDerivAt.comp z ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=z))
  have B0:=(weakP_u_deriv x (-u) (neg_ne_zero.mpr U)).hasFDerivAt.comp z ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=z))
  rw [pSlope_even] at B0
  have A:HasFDerivAt (fun y:ℝ×ℝ=>weakP x y.1) (a • ContinuousLinearMap.fst ℝ ℝ ℝ) z:=by
    convert A0 using 1
    · rfl
    · apply ContinuousLinearMap.ext;intro y;simp [a,mul_comm]
  have B:HasFDerivAt (fun y:ℝ×ℝ=>weakP x y.2) (a • ContinuousLinearMap.snd ℝ ℝ ℝ) z:=by
    convert B0 using 1
    · rfl
    · apply ContinuousLinearMap.ext;intro y;simp [a,mul_comm]
  have D:HasFDerivAt (weakJointCount x) _ z:=((A.const_mul 2).add T).prodMk ((B.const_mul 2).sub T)
  change (jacobianMatrix (fderiv ℝ (weakJointCount x) z)).det=_
  rw [D.fderiv]
  have F:d (1,-1)=d (1,0)-d (0,1):=by rw [←map_sub];congr 1 <;>norm_num
  have K:reducedSlope x u=2*a+d (1,-1):=by rw [E];unfold reducedSlope a pSlope;ring
  rw [K,F]
  simp [jacobianMatrix,Matrix.det_fin_two]
  ring

#print axioms joint_weak_gaudin
end AdS5CFT4.Perturbative.SL2TreeHexagon
