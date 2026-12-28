import AdS5CFT4.Perturbative.QSCOmegaActualJump
import AdS5CFT4.Perturbative.QSCOmegaPVConstant

/-! Actual regular value of the physical Qω cut integral
under the point-relative Lipschitz bound on its measured
source. Its true Cauchy half-sum is the finite subtracted
principal-value integral *plus* the finite-cut logarithm,
and the independent jump gives the correct two bank limits. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex Real Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem cauchy_pole_mean(x y e:ℝ)(E:0<e)(f:ℂ):
    (f/((x:ℂ)+I*e-y)+f/((x:ℂ)-I*e-y))/2=f*(regKernel e x y:ℂ):=by
  have A:(x:ℂ)+I*e-y≠0:=by
    intro H
    have J:=congrArg Complex.im H
    simp [Complex.add_im,Complex.sub_im,Complex.mul_im,E.ne'] at J
  have B:(x:ℂ)-I*e-y≠0:=by
    intro H
    have J:=congrArg Complex.im H
    simp [Complex.sub_im,Complex.mul_im,E.ne'] at J
  have P:((x:ℂ)-(y:ℂ))^2+(e:ℂ)^2≠0:=by exact_mod_cast (show (x-y)^2+e^2≠0 by positivity)
  unfold regKernel
  push_cast
  field_simp [A,B,P]
  ring_nf
  simp [I_sq] <;>ring

theorem cauchy_mean_actual(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))
    (x e:ℝ)(E:0<e):
    (cauchy g f ((x:ℂ)+I*e)+cauchy g f ((x:ℂ)-I*e))/2=
      ∫y in cutSegment g,densityInExp f y*(regKernel e x y:ℂ):=by
  have A:=cauchy_integrable g G f F _ (offCut_upper g x e E)
  have B:=cauchy_integrable g G f F _ (offCut_lower g x e E)
  unfold cauchy
  rw [←integral_add A B]
  rw [div_eq_mul_inv,mul_comm,←one_div,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  dsimp only
  rw [←cauchy_pole_mean x y e E]
  ring

def omegaPV(g:ℝ)(f:ℝ→ℂ)(x:ℝ):ℂ:=
  sourceMoment g f+I/(2*π)*PVvalue (cutLo g) (cutHi g) (expReal x) (densityInExp f)

theorem actual_omega_mean_limit(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))
    (x M:ℝ)(X:x∈Ioo (-2*g) (2*g))(M0:0≤M)
    (L:∀y∈cutSegment g,‖densityInExp f y-densityInExp f (expReal x)‖≤M*|y-expReal x|):
    Tendsto (fun e:ℝ=>(rawOmega g f (lowerBank x e)+rawOmega g f (upperBank x e))/2)
      (𝓝[>] 0) (𝓝 (omegaPV g f x)):=by
  have A:expReal x∈Ioo (cutLo g) (cutHi g):=⟨expReal_strictMono X.1,expReal_strictMono X.2⟩
  have H:= (cut_regular_limit (cutLo g) (cutHi g) (expReal x) M A
    (densityInExp f) (expDensity_continuous g G f F) M0 L).const_mul (I/(2*π))
  have K:=H.const_add (sourceMoment g f)
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  have Z:OffCut g (expCoord (upperBank x e)):=by rw [expCoord_upper x e E];exact offCut_upper _ _ _ E
  have Y:OffCut g (expCoord (lowerBank x e)):=by rw [expCoord_lower x e E];exact offCut_lower _ _ _ E
  rw [actual_omega_cauchy g G f F _ Z,actual_omega_cauchy g G f F _ Y,
    expCoord_upper x e E,expCoord_lower x e E]
  have J:=cauchy_mean_actual g G f F (expReal x) e E
  unfold cutSegment at J
  linear_combination -(I/(2*(π:ℂ)))*J

theorem actual_omega_individual_banks(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))
    (x M:ℝ)(X:x∈Ioo (-2*g) (2*g))(M0:0≤M)
    (L:∀y∈cutSegment g,‖densityInExp f y-densityInExp f (expReal x)‖≤M*|y-expReal x|):
    Tendsto (fun e:ℝ=>rawOmega g f (lowerBank x e)) (𝓝[>] 0) (𝓝 (omegaPV g f x-f x/2)) ∧
    Tendsto (fun e:ℝ=>rawOmega g f (upperBank x e)) (𝓝[>] 0) (𝓝 (omegaPV g f x+f x/2)):=by
  have A:=actual_omega_mean_limit g G f F x M X M0 L
  have B:=(physical_omega_jump g G f F x X).div_const 2
  constructor
  · have H:=A.add B
    rw [neg_div,←sub_eq_add_neg] at H
    apply H.congr
    intro e
    ring
  · have H:=A.sub B
    rw [neg_div,sub_neg_eq_add] at H
    apply H.congr
    intro e
    ring

#print axioms actual_omega_mean_limit
#print axioms actual_omega_individual_banks
end AdS5CFT4.Perturbative.QSC.Omega
