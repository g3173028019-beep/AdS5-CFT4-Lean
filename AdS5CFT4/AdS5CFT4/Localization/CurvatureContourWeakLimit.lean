import AdS5CFT4.Localization.CurvatureContourContinuity
/-! Literal contour-formula consistency check, not a claim about
the correctness of the physical QSC or the actual cusp anomalous
dimension. Equations (2.12),(A.1),(A.9),(A.10) of 2203.09556,
with the missing u_x restored from 1510.02098 D.4, are taken as
written, with the same orientation on both unit-circle pullbacks
and no extra kernel finite part or boundary contribution. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureContour
open AdS5CFT4.Localization.SchurGas
open AdS5CFT4.Localization.CuspLaurent
open AdS5CFT4.Localization.DefectBPS

lemma pole_half_integer(t:ℝ)(T:z t^2=1):
    t∈Set.range (fun n:ℤ=>(n:ℝ)/2):=by
  unfold z at T
  rw [char_pow_nat] at T
  norm_num at T
  unfold char at T
  obtain ⟨n,N⟩:=Complex.exp_eq_one_iff.mp T
  have E:=congrArg Complex.im N
  norm_num [Complex.mul_im,Complex.mul_re] at E
  refine ⟨n,?_⟩
  have L:Real.pi*(2*t-(n:ℝ))=0:=by linarith only [E]
  have J:2*t-(n:ℝ)=0:=(mul_eq_zero.mp L).resolve_left Real.pi_ne_zero
  linarith only [J]

lemma ae_off_pole:∀ᵐ t ∂circle,z t^2-1≠0:=by
  have H:∀ᵐ t ∂circle,t∉Set.range (fun n:ℤ=>(n:ℝ)/2):=
    by unfold circle; exact (Set.countable_range (fun n:ℤ=>(n:ℝ)/2)).ae_notMem _
  filter_upwards [H] with t T
  intro C
  exact T (pole_half_integer t (sub_eq_zero.mp C))

lemma ae_pair_off_pole:∀ᵐ p ∂circle2,z p.1^2-1≠0 ∧ z p.2^2-1≠0:=by
  unfold circle2
  have M:MeasurableSet {t:ℝ|z t^2-1≠0}:=
    (measurableSet_eq_fun ((z_cont.pow 2).sub continuous_const).measurable measurable_const).compl
  apply (Measure.ae_prod_iff_ae_ae (M.prod M)).2
  exact ae_off_pole.mono (fun t T=>ae_off_pole.mono (fun s S=>⟨T,S⟩))

def literalIntegral(g:ℝ):ℂ:=∫p,
  gammaKernel (realU g p.1-realU g p.2)*
    ((g:ℂ)*jac p.1)*((g:ℂ)*jac p.2)*literalSource g p.1 p.2 ∂circle2

def literalCurvature(g:ℝ):ℂ:= -4*(Bexact g:ℂ)^2-(1/2)*literalIntegral g

theorem actual_literal_integral(g:ℝ)(G:g≠0):
    literalIntegral g=(g:ℂ)^4*(∫p,measuredDensity g p ∂circle2):=by
  unfold literalIntegral
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_pair_off_pole] with p P
  have H:=actual_normalized_density g p.1 p.2 G P.1 P.2
  unfold measuredDensity
  linear_combination ((g:ℂ)^2*gammaKernel (realU g p.1-realU g p.2))*H

theorem literal_integral_constant:
    (∫p,measuredDensity 0 p ∂circle2)=16*(Real.eulerMascheroniConstant:ℂ):=by
  have E:(fun p:ℝ×ℝ=>measuredDensity 0 p)=
      fun p=>(-2*Complex.I*(Real.eulerMascheroniConstant:ℂ))*weakDensity p:=by
    funext p
    unfold measuredDensity realU
    rw [actual_norm_zero]
    simp only [mul_zero,zero_mul,sub_self,gammaKernel_zero]
  rw [E,integral_const_mul,literal_leading_residue]
  calc
    (-2*Complex.I*(Real.eulerMascheroniConstant:ℂ))*(8*Complex.I)=
      (-16*(Real.eulerMascheroniConstant:ℂ))*Complex.I^2:=by ring
    _=16*(Real.eulerMascheroniConstant:ℂ):=by rw [Complex.I_sq];ring

theorem actual_literal_weak_limit:
    Tendsto (fun g:ℝ=>literalCurvature g/(g:ℂ)^4) (𝓝[>] (0:ℝ))
      (𝓝 (-4-8*(Real.eulerMascheroniConstant:ℂ))):=by
  have B:Tendsto (fun g:ℝ=>(Bexact g/g^2:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 1):=B_weak
  have J:=Complex.continuous_ofReal.continuousAt.tendsto.comp B
  change Tendsto (fun g:ℝ=>((Bexact g/g^2:ℝ):ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (1:ℂ)) at J
  have K:=actual_measured_limit
  rw [literal_integral_constant] at K
  have H:=((J.pow 2).const_mul (-4:ℂ)).sub (K.const_mul (1/2:ℂ))
  have E:(-4:ℂ)*1^2-(1/2)*(16*(Real.eulerMascheroniConstant:ℂ))=
    -4-8*(Real.eulerMascheroniConstant:ℂ):=by ring
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with g G
  have P:0 < g:=G
  unfold literalCurvature
  rw [actual_literal_integral g P.ne']
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr P.ne']


theorem literal_coefficient_not_four:
    (-4-8*(Real.eulerMascheroniConstant:ℂ))≠4:=by
  intro H
  have E:=congrArg Complex.re H
  norm_num [Complex.mul_re] at E
  linarith [Real.one_half_lt_eulerMascheroniConstant]

#print axioms actual_literal_integral
#print axioms actual_literal_weak_limit
#print axioms literal_coefficient_not_four
end AdS5CFT4.Localization.CurvatureContour
