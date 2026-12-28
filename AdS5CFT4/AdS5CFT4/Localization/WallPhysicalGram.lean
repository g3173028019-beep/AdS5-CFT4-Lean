import AdS5CFT4.Localization.WallPhysicalClear
/-! Plancherel on the actual measured class-function Gram. -/
noncomputable section
open Complex MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate
namespace AdS5CFT4.Localization.WallObservable
open WallCartan WallHyper WallGlue

lemma lift_inner{n:ℕ}(f g:𝓢(C n,ℂ))(x:C n):
    inner ℂ (lift f x) (lift g x)=inner ℂ ((𝓕⁻ f:𝓢(C n,ℂ)) x) ((𝓕⁻ g:𝓢(C n,ℂ)) x):=by
  let c:ℂ:=(Complex.I^(n.choose 2))⁻¹
  change inner ℂ (c • ((𝓕⁻ f:𝓢(C n,ℂ)) x)) (c • ((𝓕⁻ g:𝓢(C n,ℂ)) x))=_
  have N:‖c‖=1:=by unfold c;rw [norm_inv,norm_pow,Complex.norm_I,one_pow,inv_one]
  have A:conj c*c=1:=by
    rw [mul_comm (conj c),Complex.mul_conj',N]
    norm_num
  rw [inner_smul_left,inner_smul_right]
  change conj c*(c*inner ℂ ((𝓕⁻ f:𝓢(C n,ℂ)) x) ((𝓕⁻ g:𝓢(C n,ℂ)) x))=_
  rw [←mul_assoc,A,one_mul]

lemma schwartz_gram_int{n:ℕ}(f g:𝓢(C n,ℂ)):
    Integrable (fun x:C n=>inner ℂ (f x) (g x)):=by
  apply Integrable.mono' (g.integrable.norm.const_mul ((SchwartzMap.seminorm ℝ 0 0) f))
    (f.continuous.inner g.continuous).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x=> (norm_inner_le_norm (f x) (g x)).trans
    (mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ f x) (norm_nonneg _)))

theorem measured_source_int{n:ℕ}(f g:𝓢(C n,ℂ))(F:Alt f)(G:Alt g):
    Integrable (fun x:C n=>inner ℂ (rad x*classFn f x) (rad x*classFn g x)):=by
  simp_rw [class_clear _ F,class_clear _ G]
  exact schwartz_gram_int f g

theorem measured_wall_int{n:ℕ}(f g:𝓢(C n,ℂ))(F:Alt f)(G:Alt g):
    Integrable (fun x:C n=>inner ℂ (rad x*S (classFn f) x) (rad x*S (classFn g) x)):=by
  simp_rw [wall_clear _ F,wall_clear _ G]
  exact schwartz_gram_int _ _

theorem measured_wall_unitary{n:ℕ}(f g:𝓢(C n,ℂ))(F:Alt f)(G:Alt g):
    measuredGram (S (classFn f)) (S (classFn g))=measuredGram (classFn f) (classFn g):=by
  rw [source_gram f g F G]
  unfold measuredGram
  simp_rw [wall_clear _ F,wall_clear _ G,lift_inner]
  rw [SchwartzMap.integral_inner_fourierInv_fourierInv]

#print axioms measured_wall_unitary
end AdS5CFT4.Localization.WallObservable
