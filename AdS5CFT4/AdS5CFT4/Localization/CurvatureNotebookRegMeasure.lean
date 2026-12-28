import AdS5CFT4.Localization.CurvatureNotebookSourceMeasure
/-! For every fixed positive coupling, the original
ancillary-source double circle equals an actual finite-part
double circle for all sufficiently small positive angles.
No arbitrary boundary value or normalization is fitted:
the three constants have independently vanishing measured
source masses and the finite part is derived by Abel+FTC. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureContour (gammaKernel gammaKernel_cont circle2)
open AdS5CFT4.Localization.CurvatureTiltKernel (originalK rationalKernel restSum actual_rest_cont
  constant regularK limitSlope actual_finite_part)

lemma physicalU_cont(g:ℝ):Continuous (physicalU g):=by unfold physicalU;fun_prop
lemma physicalU_bound(g:ℝ)(G:0≤g)(p:ℝ×ℝ):|physicalU g p|≤4*g:=by
  unfold physicalU
  apply (abs_sub _ _).trans
  simp only [abs_mul,abs_of_nonneg G,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  apply (add_le_add
    (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity:0≤2*g))
    (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity:0≤2*g))).trans
  ring_nf
  exact le_rfl

attribute [local irreducible] restSum CurvatureNotebook.sine2 CurvatureNotebook.cosine3 constant

lemma originalK_cont(φ:ℝ):Continuous (originalK φ):=by
  unfold originalK rationalKernel
  have C:Continuous (fun u:ℝ=>(φ,u)):=continuous_const.prodMk continuous_id
  have D:Continuous (fun u:ℝ=>restSum φ u):=actual_rest_cont.comp C
  have U:Continuous (fun u:ℝ=>(u:ℂ)):=Complex.continuous_ofReal
  have R:Continuous (fun u:ℝ=>constant φ+(u:ℂ)*(2*I*(CurvatureNotebook.sine2 φ:ℂ))+
    (u:ℂ)^2*(2*I*(CurvatureNotebook.cosine3 φ:ℂ))):=
    (continuous_const.add (U.mul_const _)).add ((U.pow 2).mul_const _)
  exact (show Continuous (fun u:ℝ=>Complex.exp ((2*φ*u:ℝ):ℂ)) by fun_prop).mul
    (R.add ((U.pow 3).mul D))

def regReduced(g φ:ℝ)(p:ℝ×ℝ):ℂ:=
    coupledMeasure g φ
      (fun p=>regularK (physicalU g p)+∫t in (0:ℝ)..φ,limitSlope (physicalU g p) t)
      (fun p=>regularK (-physicalU g p)+∫t in (0:ℝ)..φ,limitSlope (-physicalU g p) t)
      (fun p=>regularK (physicalU g p)) p

theorem actual_regularized_integral(g φ:ℝ)(G:0<g)(P:0<φ)(P1:φ≤π/2)
    (S:8*g*φ≤1):
    actualNBIntegral g φ=(-I/2)*(g:ℂ)^2*(∫p,regReduced g φ p ∂circle2):=by
  have H:|φ|<π:=by rw [abs_of_pos P];linarith [Real.pi_pos]
  let kp:ℝ×ℝ→ℂ:=fun p=>originalK φ (physicalU g p)-constant φ
  let km:ℝ×ℝ→ℂ:=fun p=>originalK φ (-physicalU g p)-constant φ
  let k0:ℝ×ℝ→ℂ:=fun p=>gammaKernel (physicalU g p)+2*I*(Real.eulerMascheroniConstant:ℂ)
  have KP:Continuous kp:=((originalK_cont φ).comp (physicalU_cont g)).sub continuous_const
  have KM:Continuous km:=((originalK_cont φ).comp (physicalU_cont g).neg).sub continuous_const
  have K0:Continuous k0:=(gammaKernel_cont.comp (physicalU_cont g)).add continuous_const
  have E:actualReduced g φ=coupledMeasure g φ (fun p=>kp p+constant φ)
    (fun p=>km p+constant φ) (fun p=>k0 p+(-2*I*(Real.eulerMascheroniConstant:ℂ))):=by
    funext p
    unfold actualReduced kp km k0 coupledMeasure
    ring
  have F(p:ℝ×ℝ):2*φ * |physicalU g p|≤1:=by
    have B:=physicalU_bound g G.le p
    exact (mul_le_mul_of_nonneg_left B (by positivity:0≤2*φ)).trans (by nlinarith only [S])
  have N(p:ℝ×ℝ):2*φ * |-physicalU g p|≤1:=by rw [abs_neg];exact F p
  have R:coupledMeasure g φ kp km k0=regReduced g φ:=by
    funext p
    unfold kp km k0 regReduced coupledMeasure
    dsimp only
    rw [actual_finite_part _ φ P P1 (F p),actual_finite_part _ φ P P1 (N p)]
    rfl
  rw [actual_original_source_integral g φ G H,E,actual_constant_shift g φ G H _ _ _ KP KM K0,R]

#print axioms actual_regularized_integral
end AdS5CFT4.Localization.CurvatureNotebookBessel
