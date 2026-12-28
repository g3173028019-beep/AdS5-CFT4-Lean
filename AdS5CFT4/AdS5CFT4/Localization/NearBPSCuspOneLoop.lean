import AdS5CFT4.Localization.NearBPSCuspWeakLimit
/-! Independent Euclidean cross-ray one-gluon/scalar angular integral
and the selected near-BPS coefficient. The color and Feynman
normalization are the standard fundamental SU(N) one-loop input;
the angular integration is actual, not read off from localization.
-/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.NearBPSCusp
def rayDensity(φ x:ℝ):ℝ:=1/(x^2+2*x*cos φ+1)
def rayPrimitive(φ x:ℝ):ℝ:=arctan ((x+cos φ)/sin φ)/sin φ
lemma ray_den{φ:ℝ}(P:0<φ)(Q:φ<π)(x:ℝ):
    x^2+2*x*cos φ+1>0:=by
  have S:=sin_pos_of_pos_of_lt_pi P Q
  nlinarith [sq_nonneg (x+cos φ),sin_sq_add_cos_sq φ,sq_pos_of_pos S]
lemma ray_jet{φ:ℝ}(P:0<φ)(Q:φ<π)(x:ℝ):
    HasDerivAt (rayPrimitive φ) (rayDensity φ x) x:=by
  have S:=sin_pos_of_pos_of_lt_pi P Q
  have A:HasDerivAt (fun y:ℝ↦(y+cos φ)/sin φ) (1/sin φ) x:=by
    simpa using (((hasDerivAt_id x).add_const (cos φ)).div_const (sin φ))
  have J:=((hasDerivAt_arctan ((x+cos φ)/sin φ)).comp x A).div_const (sin φ)
  apply J.congr_deriv
  unfold rayDensity
  have E:(1+((x+cos φ)/sin φ)^2)*(sin φ)^2=x^2+2*x*cos φ+1:=by
    field_simp [S.ne']
    nlinarith [sin_sq_add_cos_sq φ]
  rw [←E]
  simp only [div_eq_mul_inv,mul_assoc,←mul_inv,pow_two]
  ring

lemma ray_infty{φ:ℝ}(P:0<φ)(Q:φ<π):
    Tendsto (rayPrimitive φ) atTop (𝓝 (π/(2*sin φ))) :=by
  have S:=sin_pos_of_pos_of_lt_pi P Q
  have H:=(tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    ((tendsto_atTop_add_const_right atTop (cos φ) tendsto_id).atTop_div_const S)
  convert H.div_const (sin φ) using 1
  · rfl
  · ring
lemma ray_origin{φ:ℝ}(P:0<φ)(Q:φ<π):rayPrimitive φ 0=(π/2-φ)/sin φ:=by
  unfold rayPrimitive
  rw [zero_add,←show tan (π/2-φ)=cos φ/sin φ by rw [tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub]]
  rw [arctan_tan (by linarith) (by linarith)]
theorem one_gluon_angular{φ:ℝ}(P:0<φ)(Q:φ<π):
    (∫x in Ioi (0:ℝ),rayDensity φ x)=φ/sin φ:=by
  have H:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=(0:ℝ))
    (fun x _↦ray_jet P Q x) (fun x _↦by unfold rayDensity;positivity [ray_den P Q x]) (ray_infty P Q)
  rw [ray_origin P Q] at H
  convert H using 1;ring
def weakGamma(N:ℕ)(φ θ:ℝ):ℝ:=weakColor N/(8*π^2)*
    (cos φ-cos θ)*(∫x in Ioi (0:ℝ),rayDensity φ x)
theorem one_loop_nearBPS(N:ℕ){φ:ℝ}(P:0<φ)(Q:φ<π):
    HasDerivAt (weakGamma N φ) (weakColor N*φ/(8*π^2)) φ:=by
  unfold weakGamma
  rw [one_gluon_angular P Q]
  have J:=(((hasDerivAt_cos φ).const_sub (cos φ)).const_mul (weakColor N/(8*π^2))).mul_const (φ/sin φ)
  convert J using 1
  field_simp [(sin_pos_of_pos_of_lt_pi P Q).ne',pi_ne_zero]
  <;> ring
#print axioms one_gluon_angular
#print axioms one_loop_nearBPS
end AdS5CFT4.Localization.NearBPSCusp
