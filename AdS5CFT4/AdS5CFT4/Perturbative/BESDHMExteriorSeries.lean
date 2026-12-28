import AdS5CFT4.Perturbative.BESDHMExteriorKernel

/-! The complete physical-sheet DHM Cauchy series for both |x|,|y|>1.
Integrate literal angular kernels, not a separately declared
power-series coefficient. Absolute double summability of the
integral norms justifies exchange with the actual finite circle
measure. The continuous log-Gamma representation remains the
physical input described upstream. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Complex MeasureTheory Set Filter
open scoped Interval

def fullAngle:Measure ℝ:=volume.restrict (Ioc 0 (2*π))
instance fullAngleFinite:IsFiniteMeasure fullAngle:=Real.isFiniteMeasure_restrict_Ioc _ _
def fullPair:Measure (ℝ×ℝ):=fullAngle.prod fullAngle
instance fullPairFinite:IsFiniteMeasure fullPair:=inferInstanceAs (IsFiniteMeasure (fullAngle.prod fullAngle))

def exteriorRadius(x y:ℂ)(k:ℕ×ℕ):ℝ:=(1/‖x‖)^(k.1+1)*(1/‖y‖)^(k.2+1)
def exteriorTerm(g ℓ:ℝ)(x y:ℂ)(k:ℕ×ℕ)(p:ℝ×ℝ):ℂ:=
    exteriorMode x p.1 k.1*exteriorMode y p.2 k.2*(gammaKernel g ℓ p:ℂ)

theorem exterior_term_bound(g ℓ:ℝ)(x y:ℂ)(k:ℕ×ℕ)(p:ℝ×ℝ):
    ‖exteriorTerm g ℓ x y k p‖≤exteriorRadius x y k*gammaCap g ℓ:=by
  rw [exteriorTerm,norm_mul,norm_mul,exterior_mode_norm,exterior_mode_norm,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (gammaKernel_bound g ℓ p) (by positivity)

theorem exterior_term_L1(g ℓ:ℝ)(x y:ℂ)(k:ℕ×ℕ):
    Integrable (exteriorTerm g ℓ x y k) fullPair:=by
  have C:Continuous (exteriorTerm g ℓ x y k):=by
    unfold exteriorTerm exteriorMode circular
    have G:Continuous (fun p:ℝ×ℝ=>(gammaKernel g ℓ p:ℂ)):=
      Complex.continuous_ofReal.comp (gammaKernel_cont g ℓ)
    fun_prop
  exact (integrable_const (exteriorRadius x y k*gammaCap g ℓ)).mono'
    C.aestronglyMeasurable (ae_of_all _ (exterior_term_bound g ℓ x y k))

theorem integrated_norm_bound(g ℓ:ℝ)(x y:ℂ)(k:ℕ×ℕ):
    (∫p,‖exteriorTerm g ℓ x y k p‖ ∂fullPair)≤
      (gammaCap g ℓ*fullPair.real univ)*exteriorRadius x y k:=by
  calc
    _≤∫_p:ℝ×ℝ,exteriorRadius x y k*gammaCap g ℓ ∂fullPair:=
      integral_mono (exterior_term_L1 g ℓ x y k).norm (integrable_const _)
        (fun p=>exterior_term_bound g ℓ x y k p)
    _=_:=by rw [integral_const,smul_eq_mul];ring

theorem exterior_integral_summable(g ℓ:ℝ)(x y:ℂ)(X:1<‖x‖)(Y:1<‖y‖):
    Summable (fun k:ℕ×ℕ=>∫p,‖exteriorTerm g ℓ x y k p‖ ∂fullPair):=by
  apply Summable.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _))
      (integrated_norm_bound g ℓ x y) 
  exact (product_radius_summable x y X Y).mul_left _

theorem exterior_term_sum(g ℓ:ℝ)(x y:ℂ)(X:1<‖x‖)(Y:1<‖y‖)(p:ℝ×ℝ):
    HasSum (fun k:ℕ×ℕ=>exteriorTerm g ℓ x y k p)
      (exteriorKernel x p.1*exteriorKernel y p.2*(gammaKernel g ℓ p:ℂ)):=by
  have S:Summable (fun k:ℕ×ℕ=>exteriorMode x p.1 k.1*exteriorMode y p.2 k.2):=by
    apply Summable.of_norm
    simp_rw [norm_mul,exterior_mode_norm]
    exact product_radius_summable x y X Y
  exact ((exterior_geometric x X p.1).mul (exterior_geometric y Y p.2) S).mul_right _

def harmonicPair(g ℓ:ℝ)(n m:ℕ)(p:ℝ×ℝ):ℂ:=
    circular n p.1*circular m p.2*(gammaKernel g ℓ p:ℂ)

theorem harmonicPair_L1(g ℓ:ℝ)(n m:ℕ):Integrable (harmonicPair g ℓ n m) fullPair:=by
  have C:Continuous (harmonicPair g ℓ n m):=by
    unfold harmonicPair circular
    have G:Continuous (fun p:ℝ×ℝ=>(gammaKernel g ℓ p:ℂ)):=
      Complex.continuous_ofReal.comp (gammaKernel_cont g ℓ)
    fun_prop
  apply (integrable_const (gammaCap g ℓ)).mono' C.aestronglyMeasurable
  apply ae_of_all;intro p
  rw [harmonicPair,norm_mul,norm_mul,circular_norm,circular_norm,one_mul,Complex.norm_real]
  simpa only [one_mul] using gammaKernel_bound g ℓ p

def circleFactor:ℂ:=1/(2*(π:ℂ))
theorem actual_harmonic_pair(g ℓ:ℝ)(n m:ℕ):
    fullDouble g ℓ n m=circleFactor^2*∫p,harmonicPair g ℓ n m p ∂fullPair:=by
  unfold fullDouble fullCircle circleFactor
  simp_rw [intervalIntegral.integral_of_le (by positivity:0≤2*π)]
  change circleFactor*(∫θ,circular n θ*(circleFactor*(∫φ,circular m φ*
      (gammaKernel g ℓ (θ,φ):ℂ) ∂fullAngle)) ∂fullAngle)=_
  have E:(fun θ=>circular n θ*(circleFactor*(∫φ,circular m φ*(gammaKernel g ℓ (θ,φ):ℂ) ∂fullAngle)))=
      fun θ=>circleFactor*(∫φ,harmonicPair g ℓ n m (θ,φ) ∂fullAngle):=by
    funext θ
    unfold harmonicPair
    have R:(fun φ=>circular n θ*circular m φ*(gammaKernel g ℓ (θ,φ):ℂ))=
        fun φ=>circular n θ*(circular m φ*(gammaKernel g ℓ (θ,φ):ℂ)):=by funext φ;ring
    rw [R,integral_const_mul]
    ring
  rw [E,integral_const_mul,←integral_prod _ (harmonicPair_L1 g ℓ n m)]
  change circleFactor*(circleFactor*(∫p,harmonicPair g ℓ n m p ∂fullPair))=circleFactor^2*(∫p,harmonicPair g ℓ n m p ∂fullPair)
  ring

def exteriorDHM(g ℓ:ℝ)(x y:ℂ):ℂ:=circleFactor^2*
    ∫p,exteriorKernel x p.1*exteriorKernel y p.2*(gammaKernel g ℓ p:ℂ) ∂fullPair

theorem measured_mode_integral(g ℓ:ℝ)(x y:ℂ)(k:ℕ×ℕ):
    circleFactor^2*(∫p,exteriorTerm g ℓ x y k p ∂fullPair)=
      fullDouble g ℓ (k.1+1) (k.2+1)/(x^(k.1+1)*y^(k.2+1)):=by
  rw [actual_harmonic_pair]
  have E:exteriorTerm g ℓ x y k=fun p=>
      (x^(k.1+1)*y^(k.2+1))⁻¹*harmonicPair g ℓ (k.1+1) (k.2+1) p:=by
    funext p
    unfold exteriorTerm exteriorMode harmonicPair
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [E,integral_const_mul]
  ring

theorem actual_exterior_full_series(g ℓ:ℝ)(x y:ℂ)(X:1<‖x‖)(Y:1<‖y‖):
    HasSum (fun k:ℕ×ℕ=>fullDouble g ℓ (k.1+1) (k.2+1)/(x^(k.1+1)*y^(k.2+1)))
      (exteriorDHM g ℓ x y):=by
  have H:=hasSum_integral_of_summable_integral_norm (exterior_term_L1 g ℓ x y)
    (exterior_integral_summable g ℓ x y X Y)
  have E:(fun p=>∑'k:ℕ×ℕ,exteriorTerm g ℓ x y k p)=fun p=>
      exteriorKernel x p.1*exteriorKernel y p.2*(gammaKernel g ℓ p:ℂ):=
    funext (fun p=>(exterior_term_sum g ℓ x y X Y p).tsum_eq)
  rw [E] at H
  have V:=H.mul_left (circleFactor^2)
  simp_rw [measured_mode_integral] at V
  exact V

#print axioms actual_exterior_full_series
end AdS5CFT4.Perturbative.BES
