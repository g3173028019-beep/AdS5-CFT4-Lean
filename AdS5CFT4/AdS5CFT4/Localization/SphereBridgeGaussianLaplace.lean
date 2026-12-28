import AdS5CFT4.Localization.SphereBridgeExponentialBound
/-! # Genuine finite-product Gaussian moments for the fixed-rank saddle
The source is the actual full independent real increment product,
not the eigenvalue measure. Both its linear moment generating
function and its subcritical quadratic moment are evaluated
directly. This gives a rigorous upper/lower Gaussian Laplace scale.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected.WickReal.Herm
def colourSq{N m:ℕ}(z:ColourState N m):ℝ:=∑e:Edge N,∑j:Fin m,(z e j)^2
def colourDot{N m:ℕ}(h z:ColourState N m):ℝ:=∑e:Edge N,∑j:Fin m,h e j*z e j
theorem colour_sq_nonneg{N m:ℕ}(z:ColourState N m):0≤colourSq z:=by unfold colourSq;positivity
theorem colour_linear_i{N m:ℕ}(h:ColourState N m)(T:ℝ):
    Integrable (fun z:ColourState N m↦exp (T*colourDot h z)) (colourMeasure N m):=by
  have E(z:ColourState N m):exp (T*colourDot h z)=
      ∏e:Edge N,∏j:Fin m,exp ((T*h e j)*z e j):=by
    unfold colourDot
    simp_rw [mul_sum,Real.exp_sum,←mul_assoc]
  simp_rw [E]
  let F(e:Edge N)(x:cartan m):ℝ:=∏j:Fin m,exp ((T*h e j)*x j)
  have J(e:Edge N):Integrable (F e) (gaussianCartan m):=by
    unfold F
    exact Integrable.fintype_prod (f:=fun j:Fin m↦fun x:ℝ↦exp ((T*h e j)*x)) (μ:=fun _:Fin m↦stdGaussian)
      (fun j↦integrable_exp_mul_gaussianReal (μ:=0) (v:=1) (T*h e j))
  change Integrable (fun z:ColourState N m↦∏e,F e (z e)) (Measure.pi (fun _:Edge N↦gaussianCartan m))
  exact Integrable.fintype_prod J
theorem scalar_linear_mgf(t:ℝ):(∫x,exp (t*x) ∂stdGaussian)=exp (t^2/2):=by
  have H:=congrFun (mgf_fun_id_gaussianReal (μ:=0) (v:=1)) t
  unfold mgf at H
  simpa using H
theorem colour_linear_mgf{N m:ℕ}(h:ColourState N m)(T:ℝ):
    (∫z:ColourState N m,exp (T*colourDot h z) ∂colourMeasure N m)=exp (T^2*colourSq h/2):=by
  have E(z:ColourState N m):exp (T*colourDot h z)=∏e:Edge N,∏j:Fin m,exp ((T*h e j)*z e j):=by
    unfold colourDot
    simp_rw [mul_sum,Real.exp_sum,←mul_assoc]
  simp_rw [E]
  unfold colourMeasure
  rw [integral_fintype_prod_eq_prod (fun (e:Edge N) (x:cartan m)↦∏j,exp ((T*h e j)*x j))]
  have F(e:Edge N):(∫x:cartan m,∏j:Fin m,exp ((T*h e j)*x j) ∂gaussianCartan m)=
      exp (T^2*(∑j:Fin m,(h e j)^2)/2):=by
    rw [integral_fintype_prod_eq_prod (fun j:Fin m↦fun x:ℝ↦exp ((T*h e j)*x))]
    simp_rw [scalar_linear_mgf,←Real.exp_sum,mul_pow,←sum_div,←mul_sum]
  simp_rw [F,←Real.exp_sum,←sum_div,←mul_sum]
  unfold colourSq
  ring
theorem scalar_quadratic_i{b:ℝ}(B:b<1/2):
    Integrable (fun x:ℝ↦exp (b*x^2)) stdGaussian:=by
  unfold stdGaussian
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1:NNReal)≠0),gaussianPDF_def,
    integrable_withDensity_iff_integrable_smul₀' (f:=fun x:ℝ↦ENNReal.ofReal (gaussianPDFReal 0 1 x)) (ENNReal.measurable_ofReal.comp (measurable_gaussianPDFReal 0 1)).aemeasurable (by simp)]
  have H:Integrable (fun x:ℝ↦(sqrt (2*π))⁻¹*exp (-(1/2-b)*x^2)):=
    (integrable_exp_neg_mul_sq (b:=1/2-b) (by linarith)).const_mul _
  refine H.congr (Filter.Eventually.of_forall (fun x↦?_))
  change _=(ENNReal.ofReal (gaussianPDFReal 0 1 x)).toReal*exp (b*x^2)
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),gaussianPDFReal_def]
  simp only [NNReal.coe_one,mul_one,sub_zero]
  rw [mul_assoc,←exp_add]
  congr 2;ring
theorem scalar_quadratic_mgf{b:ℝ}(B:b<1/2):
    (∫x,exp (b*x^2) ∂stdGaussian)=(sqrt (1-2*b))⁻¹:=by
  unfold stdGaussian
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1:NNReal)≠0),gaussianPDF_def,
    integral_withDensity_eq_integral_toReal_smul (f:=fun x:ℝ↦ENNReal.ofReal (gaussianPDFReal 0 1 x)) (ENNReal.measurable_ofReal.comp (measurable_gaussianPDFReal 0 1)) (by simp)]
  have E(x:ℝ):(ENNReal.ofReal (gaussianPDFReal 0 1 x)).toReal • exp (b*x^2)=
      (sqrt (2*π))⁻¹*exp (-(1/2-b)*x^2):=by
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),gaussianPDFReal_def]
    simp only [NNReal.coe_one,mul_one,sub_zero,smul_eq_mul,mul_assoc,←exp_add]
    congr 2;ring
  simp_rw [E]
  rw [integral_const_mul,integral_gaussian]
  have P:0<1/2-b:=by linarith
  rw [sqrt_div pi_pos.le,sqrt_mul (by norm_num : (0:ℝ)≤2),mul_inv_rev]
  calc _=(sqrt 2*sqrt (1/2-b))⁻¹:=by field_simp
    _=_:=by rw [←sqrt_mul (by norm_num : (0:ℝ)≤2)];congr 2;ring
theorem colour_quadratic_i{N m:ℕ}{b:ℝ}(B:b<1/2):
    Integrable (fun z:ColourState N m↦exp (b*colourSq z)) (colourMeasure N m):=by
  have E(z:ColourState N m):exp (b*colourSq z)=∏e:Edge N,∏j:Fin m,exp (b*(z e j)^2):=by
    unfold colourSq
    simp_rw [mul_sum,Real.exp_sum]
  simp_rw [E]
  exact Integrable.fintype_prod (f:=fun (_:Edge N) (x:cartan m)↦∏j,exp (b*(x j)^2))
    (μ:=fun _↦gaussianCartan m) (fun _↦Integrable.fintype_prod (f:=fun (_:Fin m) (x:ℝ)↦exp (b*x^2))
      (μ:=fun _↦stdGaussian) (fun _↦scalar_quadratic_i B))
theorem colour_quadratic_mgf{N m:ℕ}{b:ℝ}(B:b<1/2):
    (∫z:ColourState N m,exp (b*colourSq z) ∂colourMeasure N m)=(sqrt (1-2*b))⁻¹^(N^2*m):=by
  have E(z:ColourState N m):exp (b*colourSq z)=∏e:Edge N,∏j:Fin m,exp (b*(z e j)^2):=by
    unfold colourSq
    simp_rw [mul_sum,Real.exp_sum]
  simp_rw [E]
  unfold colourMeasure
  rw [integral_fintype_prod_eq_prod (fun (_:Edge N) (x:cartan m)↦∏j,exp (b*(x j)^2))]
  simp_rw [integral_fintype_prod_eq_prod (fun (_:Fin m) (x:ℝ)↦exp (b*x^2)),scalar_quadratic_mgf B,prod_const,card_univ,Fintype.card_prod,Fintype.card_fin,←pow_mul]
  rw [pow_two,mul_comm m]
theorem colour_cauchy{N m:ℕ}(h z:ColourState N m):
    colourDot h z≤sqrt (colourSq h)*sqrt (colourSq z):=by
  have A:=colour_sq_nonneg h
  have B:=colour_sq_nonneg z
  have H:=Finset.sum_mul_sq_le_sq_mul_sq (s:=univ) (f:=fun (a:Edge N×Fin m)↦h a.1 a.2) (g:=fun a↦z a.1 a.2)
  have E:(∑a:Edge N×Fin m,h a.1 a.2*z a.1 a.2)=colourDot h z:=by rw [Fintype.sum_prod_type];rfl
  have F(u:ColourState N m):(∑a:Edge N×Fin m,(u a.1 a.2)^2)=colourSq u:=by rw [Fintype.sum_prod_type];rfl
  rw [E,F,F] at H
  have P:sqrt (colourSq h)^2=colourSq h:=sq_sqrt A
  have Q:sqrt (colourSq z)^2=colourSq z:=sq_sqrt B
  have K:(sqrt (colourSq h)*sqrt (colourSq z))^2=colourSq h*colourSq z:=by rw [mul_pow,P,Q]
  nlinarith [mul_nonneg (sqrt_nonneg (colourSq h)) (sqrt_nonneg (colourSq z))]
#print axioms colour_linear_mgf
#print axioms colour_quadratic_mgf
#print axioms colour_cauchy
end AdS5CFT4.Localization.SphereBridge
