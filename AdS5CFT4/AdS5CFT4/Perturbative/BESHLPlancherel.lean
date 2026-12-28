import Mathlib.Analysis.Fourier.LpSpace

/-! Bridge the actual classical Fourier integral (for an L¹
function with an independently known L² transform) to
Mathlib's genuine L² Plancherel operator. Use the original
bilinear Fourier Fubini identity on Schwartz test functions
and the injective L² embedding into tempered distributions.
This avoids assuming pointwise equality between an arbitrary
Lp representative and its classical Fourier integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory FourierTransform SchwartzMap
open scoped ComplexInnerProductSpace

theorem actual_fourier_pairing (f:ℝ→ℂ)(I:Integrable f)(g:𝓢(ℝ,ℂ)):
    (∫x:ℝ,(𝓕 g) x • f x)=∫x:ℝ,g x • (𝓕 f) x:=by
  have Ig:Integrable (g:ℝ→ℂ):=g.integrable
  have H:=VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L:=innerₗ ℝ) continuous_fourierChar continuous_inner Ig I
  rw [flip_innerₗ] at H
  rw [SchwartzMap.fourier_coe g]
  exact H

set_option backward.isDefEq.respectTransparency false in
theorem actual_toLp_pairing (f:ℝ→ℂ)(F:MemLp f 2)(g:𝓢(ℝ,ℂ)):
    (F.toLp f : 𝓢'(ℝ,ℂ)) g=∫x:ℝ,g x • f x:=by
  rw [Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [F.coeFn_toLp] with x X
  rw [X]

theorem actual_fourier_distribution {f:ℝ→ℂ}(I:Integrable f)(F:MemLp f 2)(G:MemLp (𝓕 f) 2):
    𝓕 (F.toLp f : 𝓢'(ℝ,ℂ))=(G.toLp (𝓕 f) : 𝓢'(ℝ,ℂ)):=by
  apply DFunLike.ext
  intro g
  rw [TemperedDistribution.fourier_apply,actual_toLp_pairing f F,actual_toLp_pairing (𝓕 f) G]
  exact actual_fourier_pairing f I g

theorem classical_fourier_L2 {f:ℝ→ℂ}(I:Integrable f)(F:MemLp f 2)(G:MemLp (𝓕 f) 2):
    𝓕 (F.toLp f)=G.toLp (𝓕 f):=by
  have L:Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume:Measure ℝ) 2):=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (μ:=(volume:Measure ℝ)) (F:=ℂ) (p:=2))
  apply L
  rw [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistributionCLM_apply,←Lp.fourier_toTemperedDistribution_eq]
  exact actual_fourier_distribution I F G

theorem integral_inner_toLp(f:ℝ→ℂ)(F:MemLp f 2):
    ⟪F.toLp f,F.toLp f⟫ =((∫x:ℝ,‖f x‖^2:ℝ):ℂ):=by
  rw [L2.inner_def]
  calc
    _=∫x:ℝ,((‖f x‖^2:ℝ):ℂ):=by
      apply integral_congr_ae
      filter_upwards [F.coeFn_toLp] with x X
      rw [X,inner_self_eq_norm_sq_to_K]
      push_cast <;>rfl
    _=_:=integral_ofReal

theorem measured_plancherel {f:ℝ→ℂ}(I:Integrable f)(F:MemLp f 2)(G:MemLp (𝓕 f) 2):
    (∫x:ℝ,‖(𝓕 f) x‖^2)=∫x:ℝ,‖f x‖^2:=by
  have H:=Lp.inner_fourier_eq (F.toLp f) (F.toLp f)
  rw [classical_fourier_L2 I F G,integral_inner_toLp,integral_inner_toLp] at H
  exact Complex.ofReal_injective H

#print axioms classical_fourier_L2
#print axioms measured_plancherel
end AdS5CFT4.Perturbative.BES
