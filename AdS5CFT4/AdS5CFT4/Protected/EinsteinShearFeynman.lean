import AdS5CFT4.Protected.EinsteinShearMoments
/-! # Schwinger parameter for two BF legs with off-diagonal tensor numerator
Work at any positive bulk depth. Absolute convergence of the signed joint
integral follows from an integrable sum of fourth-power kernels, not from
formal tensor cancellation or an exchange without a Fubini bound. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.EinsteinShear
open Real Set Filter MeasureTheory Contact
def den (z:ℝ) (u a:E4):=z^2+dist u a^2
def num (i j:I) (u a b:E4):=(u i-a i)*(u j-b j)
def mix (z:ℝ) (a b:E4) (t:ℝ) (u:E4):=t^2/(den z u a+t*den z u b)^6
def core (z:ℝ) (i j:I) (a b u:E4):=num i j u a b/(den z u a^3*den z u b^3)
def signedMix (z:ℝ) (i j:I) (a b:E4) (t:ℝ) (u:E4):=num i j u a b*mix z a b t u

lemma den_pos {z:ℝ} (hz:0<z) (u a:E4):0<den z u a:=by unfold den;positivity
lemma mixed_point {z:ℝ} (hz:0<z) (a b u:E4):
    (∫ t,mix z a b t u ∂rayMeasure)=1/(30*(den z u a)^3*(den z u b)^3):=by
  have H:=feynman (den_pos hz u a) (den_pos hz u b) (by norm_num : 0<(3:ℝ)) (by norm_num : 0<(3:ℝ))
  have E:(fun t=>mix z a b t u)=mixedDen (den z u a) (den z u b) 3 3:=by
    funext t;norm_num [mix,mixedDen,rpow_neg_eq_inv_rpow,div_eq_mul_inv]
  rw [E,H,beta];norm_num [rpow_neg_eq_inv_rpow,Gamma_nat_eq_factorial];ring

private lemma bound_slot {z:ℝ} (hz:0<z) (i:I) (u a:E4):
    z*|u i-a i|≤den z u a:=by
  have E:|u i-a i|≤dist u a:=by simpa [dist_eq_norm] using PiLp.norm_apply_le (u-a) i
  unfold den;nlinarith only [mul_le_mul_of_nonneg_left E hz.le,sq_nonneg (z-dist u a),sq_nonneg z,sq_nonneg (dist u a)]
lemma coreL1 {z:ℝ} (hz:0<z) (i j:I) (a b:E4):Integrable (core z i j a b):=by
  have W (a:E4):Integrable (fun u=>((den z u a)^4)⁻¹):=by
    simpa only [weight,den,add_comm (z^2)] using weightL1 (sq_pos_of_pos hz) 4 (by norm_num) a
  apply (((W a).add (W b)).const_mul (1/z^2)).mono'
    (by apply Measurable.aestronglyMeasurable;unfold core num den;fun_prop)
  filter_upwards with u
  let A:=den z u a;let B:=den z u b
  have hA:0<A:=den_pos hz _ _; have hB:0<B:=den_pos hz _ _
  have h1:=mul_le_mul (bound_slot hz i u a) (bound_slot hz j u b) (by positivity) hA.le
  have H:z^2*(|u i-a i| * |u j-b j|)≤A*B:=by nlinarith only [h1]
  have FG:((A^2*B^2)⁻¹:ℝ)≤(A^4)⁻¹+(B^4)⁻¹:=by
    field_simp [hA.ne',hB.ne'];nlinarith [sq_nonneg (A^2-B^2),sq_nonneg (A*B)]
  change ‖((u i-a i)*(u j-b j))/(A^3*B^3)‖≤(1/z^2)*((A^4)⁻¹+(B^4)⁻¹)
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by positivity : 0<A^3*B^3)]
  calc _≤(1/z^2)*(A^2*B^2)⁻¹:=by
          field_simp [hz.ne',hA.ne',hB.ne'];nlinarith only [H]
       _≤_:=mul_le_mul_of_nonneg_left FG (by positivity)

theorem signed_fubini {z:ℝ} (hz:0<z) (i j:I) (a b:E4):
    Integrable (Function.uncurry (signedMix z i j a b)) (rayMeasure.prod volume):=by
  let F:=fun (u:E4) (t:ℝ)=>signedMix z i j a b t u
  have hm:Measurable (Function.uncurry F):=by unfold F signedMix mix den num Function.uncurry;fun_prop
  have HH (u:E4):Integrable (fun t=>mix z a b t u) rayMeasure:=by
    apply Integrable.of_integral_ne_zero;rw [mixed_point hz];have A:=den_pos hz u a;have B:=den_pos hz u b;positivity
  have E (u:E4):(∫ t,‖F u t‖ ∂rayMeasure)=‖core z i j a b u‖/30:=by
    have K (t:ℝ):‖F u t‖=|num i j u a b| *mix z a b t u:=by
      unfold F signedMix;rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤mix z a b t u by unfold mix;positivity)]
    simp_rw [K];rw [integral_const_mul,mixed_point hz,core,Real.norm_eq_abs,abs_div,abs_of_pos (show 0<(den z u a)^3*(den z u b)^3 by have A:=den_pos hz u a;have B:=den_pos hz u b;positivity)]
    field_simp [show den z u a≠0 from (den_pos hz u a).ne',show den z u b≠0 from (den_pos hz u b).ne'] <;> ring
  have prodL:Integrable (Function.uncurry F) (volume.prod rayMeasure):=by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with u
      exact (HH u).const_mul (num i j u a b)
    · change Integrable (fun u=>∫ t,‖F u t‖ ∂rayMeasure) _
      simp_rw [E];exact (coreL1 hz i j a b).norm.div_const 30
  exact prodL.swap

theorem feynman_shear {z:ℝ} (hz:0<z) (i j:I) (a b:E4):
    (∫ u,core z i j a b u)=30*(∫ t,(∫ u,signedMix z i j a b t u) ∂rayMeasure):=by
  have E (u:E4):(∫ t,signedMix z i j a b t u ∂rayMeasure)=core z i j a b u/30:=by
    simp only [signedMix,integral_const_mul,mixed_point hz,core]
    have A:=den_pos hz u a;have B:=den_pos hz u b;field_simp [A.ne',B.ne'] <;> ring
  have H:=integral_integral_swap (signed_fubini hz i j a b)
  simp_rw [E] at H;rw [integral_div] at H;linarith
end AdS5CFT4.Protected.Witten.EinsteinShear
#print axioms AdS5CFT4.Protected.Witten.EinsteinShear.feynman_shear
