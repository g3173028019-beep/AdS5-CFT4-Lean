import AdS5CFT4.Perturbative.CuspLadderWeakMass
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Sharp weak-coupling lower energy bound on the entire previously
defined actual differentiable L² trial class. No assumed ground
eigenfunction or replacement of the potential by a delta function. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real Filter Set MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem trial_cross_L1(F:Trial):Integrable (fun x=>F.f x*F.v x):=by
  have M:Measurable F.f:=(continuous_iff_continuousAt.mpr (fun x=>(F.jet x).continuousAt)).measurable
  have V:Measurable F.v:=by
    rw [show F.v=deriv F.f from funext (fun x=>(F.jet x).deriv.symm)]
    exact measurable_deriv _
  apply ((F.norm_L1.add F.kinetic_L1).div_const 2).mono' (M.mul V).aestronglyMeasurable
  apply ae_of_all;intro x
  change ‖F.f x*F.v x‖≤(F.f x^2+F.v x^2)/2
  rw [Real.norm_eq_abs,abs_mul]
  nlinarith [sq_nonneg (|F.f x|-|F.v x|),sq_abs (F.f x),sq_abs (F.v x)]

theorem trial_Sobolev_point(F:Trial)(x:ℝ):
    F.f x^2≤∫y:ℝ,|F.f y*F.v y|:=by
  let f:=fun y:ℝ=>F.f y^2
  let v:=fun y:ℝ=>2*(F.f y*F.v y)
  have D:∀y,HasDerivAt f (v y) y:=by
    intro y;apply ((F.jet y).pow 2).congr_deriv;dsimp [v];ring
  have I:Integrable v:=(trial_cross_L1 F).const_mul 2
  have L:Tendsto f atBot (𝓝 0):=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a:=0) (fun y _=>D y) I.integrableOn F.norm_L1.integrableOn
  have U:Tendsto f atTop (𝓝 0):=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a:=0) (fun y _=>D y) I.integrableOn F.norm_L1.integrableOn
  have A: (∫ y in Iic x,v y)=f x:=by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun y _=>D y) I.integrableOn L,sub_zero]
  have B: (∫ y in Ioi x,v y)= -f x:=by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _=>D y) I.integrableOn U,zero_sub]
  have C:f x≤∫ y in Iic x,|v y|:=by
    have T:=abs_integral_le_integral_abs (μ:=volume.restrict (Iic x)) (f:=v)
    rw [A,abs_of_nonneg (sq_nonneg _)] at T
    exact T
  have E:f x≤∫ y in Ioi x,|v y|:=by
    have T:=abs_integral_le_integral_abs (μ:=volume.restrict (Ioi x)) (f:=v)
    rw [B,abs_neg,abs_of_nonneg (sq_nonneg _)] at T
    exact T
  have S:(∫ y in Iic x,|v y|)+(∫ y in Ioi x,|v y|)=∫ y:ℝ,|v y|:=by
    rw [←setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi I.abs.integrableOn I.abs.integrableOn,
      Set.Iic_union_Ioi,setIntegral_univ]
  have J:(∫ y:ℝ,|v y|)=2*(∫y:ℝ,|F.f y*F.v y|):=by
    simp_rw [v,abs_mul (2:ℝ),abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
    rw [integral_const_mul]
  change f x≤_
  linarith

theorem trial_sharp_lower{κ φ:ℝ}(K:0≤κ)(P:0<φ)(Q:φ<π)(F:Trial):
    -(κ*shapeMass φ)^2/4≤rayleigh κ φ F:=by
  let M:=shapeMass φ
  let W:=∫x:ℝ,|F.f x*F.v x|
  have S:0<M:=shapeMass_pos P Q
  have X:(∫x:ℝ,shape φ x*F.f x^2)≤M*W:=by
    have E:=integral_mono (actual_potential_L1 (EuclideanCusp.cos_lower φ P Q) F)
      ((shape_L1_mass P Q).1.mul_const W)
      (fun x=>mul_le_mul_of_nonneg_left (trial_Sobolev_point F x) (shape_bound (EuclideanCusp.cos_lower φ P Q) x).1)
    simpa only [integral_mul_const,M,shapeMass] using E
  have I:Integrable (fun x=>κ*M*|F.f x*F.v x|):=(trial_cross_L1 F).abs.const_mul _
  have J:Integrable (fun x=>F.v x^2 + (κ*M)^2/4*F.f x^2):=F.kinetic_L1.add (F.norm_L1.const_mul _)
  have Y:=integral_mono I J (fun x=>by
    rw [abs_mul]
    nlinarith [sq_nonneg (|F.v x|-κ*M*|F.f x|/2),sq_abs (F.v x),sq_abs (F.f x)])
  rw [integral_const_mul,integral_add F.kinetic_L1 (F.norm_L1.const_mul _),integral_const_mul] at Y
  change κ*M*W≤_ at Y
  have Z:=mul_le_mul_of_nonneg_left X K
  unfold rayleigh kinetic potential trialNorm
  have U:=((le_div_iff₀ F.norm_pos).2 (show -(κ*M)^2/4*(∫x:ℝ,F.f x^2)≤
    (∫x:ℝ,F.v x^2)-κ*(∫x:ℝ,shape φ x*F.f x^2) by linarith))
  convert U using 1 <;> ring

theorem ground_weak_lower{κ φ:ℝ}(K:0≤κ)(P:0<φ)(Q:φ<π)(F:Trial):
    -(κ*shapeMass φ)^2/4≤groundEnergy κ φ:=by
  unfold groundEnergy
  apply le_csInf (show (Set.range (rayleigh κ φ)).Nonempty from ⟨_,F,rfl⟩)
  rintro _ ⟨G,rfl⟩
  exact trial_sharp_lower K P Q G

#print axioms trial_Sobolev_point
#print axioms ground_weak_lower
end AdS5CFT4.Perturbative.CuspLadder
