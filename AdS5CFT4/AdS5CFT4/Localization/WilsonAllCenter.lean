import AdS5CFT4.Localization.WilsonTripleSUWeakTaylor
/-! Actual center removal for an arbitrary finite number of
coincident circle insertions at arbitrary signed real sources.
The whole Gaussian center is independently measured; no
extrapolation of the earlier two-trace factor or only its leading
large-N expansion. -/
noncomputable section
open Real MeasureTheory Finset ProbabilityTheory
namespace AdS5CFT4.Localization.WilsonTriple
open AnnularCenter MassLinear

theorem exponential_center_factor{N:ℕ}(H:0<N)(f:cartan N→ℝ)(F:Measurable f)(s:ℝ):
    (∫x:cartan N,exp (s*center x)*f (traceFree x) ∂weylMeasure N)=
      exp (s^2/2)*(∫x:cartan N,f (traceFree x) ∂weylMeasure N):=by
  have A:Measurable (center (N:=N)):=by unfold center DGWGapGaussian.lin a;fun_prop
  have B:Measurable (traceFree (N:=N)):=by unfold traceFree;fun_prop
  have W:Measurable (weylWeight (N:=N)):=by
    simp_rw [show (weylWeight : cartan N→ℝ)=fun x↦(∏ i:Fin N,∏j∈Finset.Ioi i,(x j-x i))^2 from funext weylWeight_differences]
    fun_prop
  let g:=fun x:cartan N↦weylWeight x*f x
  have E:Measurable (fun z:ℝ↦exp (s*z)):=by fun_prop
  have I:IndepFun (fun x:cartan N↦exp (s*center x)) (fun x:cartan N↦g (traceFree x)) (gaussianCartan N):=
    (actual_independent H).comp (φ:=fun z:ℝ↦exp (s*z)) (ψ:=g) E (W.mul F)
  have D:=I.integral_fun_mul_eq_mul_integral (E.comp A).aestronglyMeasurable ((W.mul F).comp B).aestronglyMeasurable
  have C:(∫x:cartan N,exp (s*center x) ∂gaussianCartan N)=exp (s^2/2):=by
    rw [←integral_map (f:=fun z:ℝ↦exp (s*z)) A.aemeasurable E.aestronglyMeasurable,center_map H]
    simpa [tiltedMoment] using tiltedMoment_zero s
  rw [C] at D
  simp_rw [g,centered_weight] at D
  rw [integral_weylMeasure,integral_weylMeasure]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using D

def productTrace{m:ℕ}(N:ℕ)(t:Fin m→ℝ)(x:cartan N):ℝ:=∏a:Fin m,rawTrace N (t a) x
def centeredTraceProduct{m:ℕ}(N:ℕ)(t:Fin m→ℝ)(x:cartan N):ℝ:=productTrace N t (traceFree x)
lemma raw_meas(N:ℕ)(t:ℝ):Measurable (rawTrace N t):=by unfold rawTrace e;fun_prop
theorem product_meas{m:ℕ}(N:ℕ)(t:Fin m→ℝ):Measurable (productTrace N t):=by
  unfold productTrace rawTrace e
  fun_prop
theorem centered_product_meas{m:ℕ}(N:ℕ)(t:Fin m→ℝ):Measurable (centeredTraceProduct N t):=
  (product_meas N t).comp (by unfold traceFree;fun_prop)
lemma trace_nonneg(N:ℕ)(t:ℝ)(x:cartan N):0≤rawTrace N t x:=by
  unfold rawTrace e
  positivity
lemma centered_raw_bound{N:ℕ}(H:0<N)(t:ℝ)(x:cartan N):
    rawTrace N t (traceFree x)≤(N:ℝ)*exp (2*|t| * size x):=by
  unfold rawTrace e
  calc
    _≤∑_:Fin N,exp (2*|t| * size x):=by
      apply sum_le_sum
      intro i _
      apply exp_le_exp.mpr
      have A:=mul_le_mul_of_nonneg_left (center_bound H x i) (abs_nonneg t)
      calc t*traceFree x i≤|t*traceFree x i|:=le_abs_self _
           _≤_:=by rw [abs_mul];nlinarith only [A]
    _=_:=by simp
lemma raw_bound(N:ℕ)(t:ℝ)(x:cartan N):
    rawTrace N t x≤(N:ℝ)*exp (2*|t| * size x):=by
  unfold rawTrace e
  calc
    _≤∑_:Fin N,exp (2*|t| * size x):=by
      apply sum_le_sum
      intro i _
      apply exp_le_exp.mpr
      have A:=mul_le_mul_of_nonneg_left (coord_le x i) (abs_nonneg t)
      calc t*x i≤|t*x i|:=le_abs_self _
           _≤_:=by rw [abs_mul];nlinarith [mul_nonneg (abs_nonneg t) (size_nonneg x)]
    _=_:=by simp

def productCap{m:ℕ}(N:ℕ)(t:Fin m→ℝ)(x:cartan N):ℝ:=(N:ℝ)^m*exp (2*(∑i:Fin m,|t i|)*size x)
theorem all_raw_integrable{m:ℕ}(N:ℕ)(t:Fin m→ℝ):Integrable (productTrace N t) (weylMeasure N):=by
  apply ((size_exp N (2*∑i:Fin m,|t i|)).const_mul ((N:ℝ)^m)).mono' (product_meas N t).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  unfold productTrace
  rw [abs_of_nonneg (prod_nonneg (fun _ _↦trace_nonneg _ _ _))]
  calc
    _≤∏i:Fin m,(N:ℝ)*exp (2*|t i| * size x) :=prod_le_prod₀ (fun _ _↦trace_nonneg _ _ _) (fun i _↦raw_bound N _ _)
    _=_:=by
      rw [prod_mul_distrib,←exp_sum]
      simp only [prod_const,card_univ,Fintype.card_fin]
      congr 2
      rw [mul_sum,sum_mul]
theorem all_centered_integrable{m N:ℕ}(H:0<N)(t:Fin m→ℝ):Integrable (centeredTraceProduct N t) (weylMeasure N):=by
  apply ((size_exp N (2*∑i:Fin m,|t i|)).const_mul ((N:ℝ)^m)).mono' (centered_product_meas N t).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  unfold centeredTraceProduct productTrace
  rw [abs_of_nonneg (prod_nonneg (fun _ _↦trace_nonneg _ _ _))]
  calc
    _≤∏i:Fin m,(N:ℝ)*exp (2*|t i| * size x) :=prod_le_prod₀ (fun _ _↦trace_nonneg _ _ _) (fun i _↦centered_raw_bound H _ _)
    _=_:=by
      rw [prod_mul_distrib,←exp_sum]
      simp only [prod_const,card_univ,Fintype.card_fin]
      congr 2
      rw [mul_sum,sum_mul]

theorem raw_split{N:ℕ}(H:0<N)(t:ℝ)(x:cartan N):
    rawTrace N t x=exp ((t/sqrt N)*center x)*rawTrace N t (traceFree x):=by
  have N0:(N:ℝ)≠0:=by exact_mod_cast H.ne'
  unfold rawTrace e traceFree
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←exp_add,center_read]
  congr 1
  have K:sqrt (N:ℝ)≠0:=(sqrt_pos.2 (by positivity)).ne'
  field_simp [K,N0]
  rw [sq_sqrt (show 0≤(N:ℝ) by positivity)]
  ring
theorem raw_product_split{m N:ℕ}(H:0<N)(t:Fin m→ℝ)(x:cartan N):
    productTrace N t x=exp (((∑a:Fin m,t a)/sqrt N)*center x)*centeredTraceProduct N t x:=by
  unfold productTrace centeredTraceProduct
  conv_lhs=>enter [2,i];rw [raw_split H]
  rw [prod_mul_distrib,←exp_sum]
  congr 2
  rw [sum_div,Finset.sum_mul]

theorem all_center_moments{m N:ℕ}(H:0<N)(t:Fin m→ℝ):
    avg N (centeredTraceProduct N t)=exp (-(∑i:Fin m,t i)^2/(2*N))*avg N (productTrace N t):=by
  let s:ℝ:=(∑i:Fin m,t i)/sqrt N
  have E:=exponential_center_factor H (productTrace N t) (product_meas N t) s
  have A:(fun x:cartan N↦exp (s*center x)*productTrace N t (traceFree x))=productTrace N t:=by
    funext x
    exact (raw_product_split H t x).symm
  rw [A] at E
  unfold s at E
  rw [div_pow,sq_sqrt (show 0≤(N:ℝ) by positivity),div_div] at E
  unfold avg centeredTraceProduct
  rw [E,←mul_div_assoc,←mul_assoc,←exp_add]
  rw [show -(∑i:Fin m,t i)^2/(2*N)+(∑i:Fin m,t i)^2/((N:ℝ)*2)=0 by ring,exp_zero,one_mul]

#print axioms exponential_center_factor
#print axioms all_centered_integrable
#print axioms all_center_moments
end AdS5CFT4.Localization.WilsonTriple
