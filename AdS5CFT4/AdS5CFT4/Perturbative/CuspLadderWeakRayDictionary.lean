import AdS5CFT4.Perturbative.CuspLadderWeakLimit
import AdS5CFT4.Perturbative.EuclideanCuspCutoff

/-! Independent original two-ray one-loop cross-check. In the planar
imaginary-internal-angle double scaling the physical polarization
contraction is cosh τ and λ=4π²κ e^(−τ). These are the original
ladder-limit physical inputs, not a proof of analytic continuation
of the complete SYM perturbation theory. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real Filter
open scoped Topology

def weakRayPref(κ φ τ:ℝ):ℝ:=κ/2*exp (-τ)*(cos φ-cosh τ)
def weakRayCut(κ φ τ L:ℝ):ℝ:=weakRayPref κ φ τ*(EuclideanCusp.squareCut φ L/L)

theorem actual_weakRay_log(κ τ:ℝ){φ:ℝ}(P:0<φ)(Q:φ<π):
    Tendsto (weakRayCut κ φ τ) atTop (𝓝 (weakRayPref κ φ τ*(φ/sin φ))):=
  (EuclideanCusp.square_log_limit φ P Q).const_mul _

theorem actual_weakRay_scaling(κ:ℝ){φ:ℝ}(P:0<φ)(Q:φ<π):
    Tendsto (fun τ=>weakRayPref κ φ τ*(φ/sin φ)) atTop (𝓝 (-κ*shapeMass φ)):=by
  have T: Tendsto (fun τ:ℝ=>exp (-τ)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have E:∀τ:ℝ,exp (-τ)*cosh τ=(1+(exp (-τ))^2)/2:=by
    intro τ
    rw [cosh_eq,←mul_div_assoc,mul_add,←exp_add,neg_add_cancel,exp_zero,pow_two]
  have L:=(((T.mul_const (cos φ)).sub (((T.pow 2).const_add 1).div_const 2)).const_mul (κ/2)).mul_const (φ/sin φ)
  have A:κ/2*(0*cos φ-(1+0^2)/2)*(φ/sin φ)= -κ*shapeMass φ:=by
    rw [(shape_L1_mass P Q).2];ring
  have B:Tendsto (fun τ:ℝ=>κ/2*(exp (-τ)*cos φ-(1+exp (-τ)^2)/2)*(φ/sin φ)) atTop (𝓝 (-κ*shapeMass φ)):=by
    rw [←A];simpa only [add_comm (1:ℝ)] using L
  apply B.congr
  intro τ
  unfold weakRayPref
  rw [←E]
  ring

theorem actual_weak_cusp_dictionary{φ:ℝ}(P:0<φ)(Q:φ<π):
    (∀κ τ:ℝ,Tendsto (weakRayCut κ φ τ) atTop (𝓝 (weakRayPref κ φ τ*(φ/sin φ)))) ∧
    (∀κ:ℝ,Tendsto (fun τ=>weakRayPref κ φ τ*(φ/sin φ)) atTop (𝓝 (-κ*shapeMass φ))) ∧
    Tendsto (fun κ:ℝ=> -2*sqrt (-groundEnergy κ φ)/κ) (𝓝[>] 0) (𝓝 (-shapeMass φ)):=by
  refine ⟨fun κ τ=>actual_weakRay_log κ τ P Q,fun κ=>actual_weakRay_scaling κ P Q,?_⟩
  have H:=(actual_weak_cusp_exponent P Q).neg
  rw [←(shape_L1_mass P Q).2] at H
  convert H using 1
  funext κ;ring

#print axioms actual_weak_cusp_dictionary
end AdS5CFT4.Perturbative.CuspLadder
