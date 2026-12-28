import AdS5CFT4.Localization.CurvatureNotebookConjugate
import AdS5CFT4.Localization.CurvatureActualAngleFirst
/-! The measured normalized curvature is genuinely real,
not just numerically almost real. Conjugation reverses both
actual circles and the three imaginary kernels, and the
physical angular limit preserves this reality. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (circle2)
open AdS5CFT4.Localization.SchurGas (circle)

theorem actual_torus_invert(f:Point→ℂ)(F:Continuous f)(P:TorusPeriodic f):
    (∫p,f (invertPair p) ∂circle2)=∫p,f p ∂circle2:=by
  have C:Continuous invertPair:=continuous_fst.neg.prodMk continuous_snd.neg
  have A:Integrable (fun p=>f (invertPair p)) circle2:=circle_integrable (F.comp C)
  have B:Integrable f circle2:=circle_integrable F
  unfold circle2 at *
  rw [integral_prod _ A,integral_prod _ B]
  have E(t:ℝ):(∫s,f (invertPair (t,s)) ∂circle)=∫s,f (-t,s) ∂circle:=
    inversion_integral (fun s=>f (-t,s)) (fun s=>P.y (-t) s)
  simp_rw [E]
  have H:Function.Periodic (fun t=>∫s,f (t,s) ∂circle) 1:=by
    intro t;dsimp only;simp_rw [P.x]
  exact inversion_integral _ H

lemma regReduced_periodic(g φ:ℝ):TorusPeriodic (regReduced g φ):=by
  constructor <;> intro t s <;> unfold regReduced coupledMeasure plusSeparated minusSeparated zeroSeparated
    srcA srcB srcC srcD srcE srcF srcX srcY <;> dsimp only
  · simp only [w_periodic t,jac_periodic t,eMinus_periodic g φ t,ePlus_periodic g φ t,rAll_periodic g φ t,z_periodic t,
      physicalU_h,angD_perX]
  · simp only [w_periodic s,jac_periodic s,eMinus_periodic g φ s,ePlus_periodic g φ s,rAll_periodic g φ s,z_periodic s,
      physicalU_h,angD_perY]

lemma regReduced_cont(g φ:ℝ)(G:0<g)(P:0<φ)(Q:φ≤1/2):Continuous (regReduced g φ):=by
  have N:g*φ≠0:=mul_ne_zero G.ne' P.ne'
  have E:g*φ/g=φ:=by field_simp
  have B:|g*φ/g|≤1:=by rw [E,abs_of_pos P];linarith
  have D:regReduced g φ=angularDensity g (g*φ):=by
    funext p
    rw [actual_angular_density g _ G N B p,E]
  rw [D]
  have W:g*φ∈Icc (-(g/2)) (g/2):=⟨by nlinarith [mul_pos G P],by nlinarith [mul_le_mul_of_nonneg_left Q G.le]⟩
  exact expansion_slice_value_cont (angularExpansion g G) _ W

lemma integral_reg_conj(g φ:ℝ)(G:0<g)(P:0<φ)(Q:φ≤1/2):
    conj (∫p,regReduced g φ p ∂circle2)= -(∫p,regReduced g φ p ∂circle2):=by
  rw [←integral_conj]
  simp_rw [regReduced_conj,integral_neg]
  rw [actual_torus_invert _ (regReduced_cont g φ G P Q) (regReduced_periodic g φ)]

theorem actual_NB_conj(g φ:ℝ)(G:0<g)(P:0<φ)(Q:φ≤1/2)(B:8*g*φ≤1):
    conj (actualNBIntegral g φ)=actualNBIntegral g φ:=by
  rw [actual_regularized_integral g φ G P (by linarith [Real.pi_gt_three]) B]
  simp only [map_mul,map_div₀,map_neg,map_ofNat,map_pow,Complex.conj_ofReal,Complex.conj_I]
  rw [integral_reg_conj g φ G P Q]
  ring

theorem actual_curvature_conj(g:ℝ)(G:0<g):conj (sourceCurvature g)=sourceCurvature g:=by
  have L:=actual_angle_first g G
  have C:=Complex.continuous_conj.continuousAt.tendsto.comp L
  have C':Tendsto (fun φ:ℝ=>actualNBIntegral g φ/(φ:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (conj (sourceCurvature g))):=by
    apply C.congr'
    let r:=min (1/2:ℝ) (1/(8*g))
    have R:0<r:=lt_min (by norm_num) (by positivity)
    filter_upwards [near_radius R,self_mem_nhdsWithin] with φ B P
    have Q:φ≤1/2:=B.2.trans (min_le_left _ _)
    have P0:0<φ:=P
    have W:8*g*φ≤1:=by
      have J:=mul_le_mul_of_nonneg_left (B.2.trans (min_le_right (1/2:ℝ) (1/(8*g)))) (show 0≤8*g by positivity)
      have E:8*g*(1/(8*g))=1:=by field_simp
      rwa [E] at J
    change conj (actualNBIntegral g φ/(φ:ℂ)^2)=_
    rw [map_div₀,map_pow,Complex.conj_ofReal,actual_NB_conj g φ G P0 Q W]
  exact tendsto_nhds_unique C' L

theorem actual_curvature_real(g:ℝ)(G:0<g):(sourceCurvature g).im=0:=by
  have H:=congrArg Complex.im (actual_curvature_conj g G)
  rw [Complex.conj_im] at H
  linarith

def realCurvature(g:ℝ):ℝ:=(sourceCurvature g).re
theorem actual_real_readout(g:ℝ)(G:0<g):(realCurvature g:ℂ)=sourceCurvature g:=by
  apply Complex.ext
  · simp [realCurvature]
  · rw [Complex.ofReal_im,actual_curvature_real g G]

theorem actual_real_weak:
    Tendsto (fun g:ℝ=>realCurvature g/g^4) (𝓝[>] (0:ℝ)) (𝓝 4):=by
  have L:=Complex.continuous_re.continuousAt.tendsto.comp true_angle_first_weak
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with g G
  change (sourceCurvature g/(g:ℂ)^4).re=_
  rw [←actual_real_readout g (show 0<g from G),←Complex.ofReal_pow,←Complex.ofReal_div,Complex.ofReal_re]

#print axioms actual_curvature_real
#print axioms actual_real_weak
end AdS5CFT4.Localization.CurvatureNotebookBessel
