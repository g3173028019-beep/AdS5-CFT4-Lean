import AdS5CFT4.Protected.ContactFrame

/-! Real conformal Riesz two-propagator convolution, uniformly
in the genuine Euclidean boundary dimension n>0. This is the
convergent ingredient for an actual scalar shadow/OPE transform
in four dimensions, and may also be reused in dimensions 2/3.
Every Feynman parameter and interchange uses the existing
independently measured common mathematics, not transferred
ABJM or SYM physical weights. -/
noncomputable section
namespace AdS5CFT4.Protected.Shadow
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten
open AdS5CFT4.Protected.Witten.Contact
open scoped Topology
variable {n:ℕ}[Nonempty (Fin n)]

def riesz(a:ℝ)(p x:E n):ℝ:=(dist x p^2)^(-a)
def pairRiesz(a b:ℝ)(p q x:E n):ℝ:=riesz a p x*riesz b q x
def rieMix(a b:ℝ)(p q:E n)(t:ℝ)(x:E n):ℝ:=
  mixedDen (dist x p^2) (dist x q^2) a b t
def excess(n:ℕ)(a b:ℝ):ℝ:=a+b-(n:ℝ)/2
def convCoeff(n:ℕ)(a b:ℝ):ℝ:=
  kernelMass n (a+b)*beta ((n:ℝ)/2-a) ((n:ℝ)/2-b)/beta b a
lemma pair_feynman(a b:ℝ)(ha:0<a)(hb:0<b)(p q x:E n)(hp:x≠p)(hq:x≠q):
    (∫t,rieMix a b p q t x ∂rayMeasure)=pairRiesz a b p q x*beta b a:=by
  unfold rieMix pairRiesz riesz
  exact feynman (sq_pos_of_pos (dist_pos.mpr hp)) (sq_pos_of_pos (dist_pos.mpr hq)) ha hb
lemma spatial_mix(a b:ℝ)(p q:E n)(hpq:p≠q)(t:ℝ)(ht:0<t):
    (∫x:E n,rieMix a b p q t x)=kernelMass n (a+b)*(dist p q)^(-2*excess n a b)*
      ray ((n:ℝ)/2-a) ((n:ℝ)/2-b) t:=by
  let M:=shiftMass t (dist p q)
  have hM:0<M:=shift_pos ht (dist_pos.mpr hpq)
  have E(x:E n):rieMix a b p q t x=
      (t^(b-1)*(1+t)^(-(a+b)))*(dist x (center t p q)^2+M)^(-(a+b)):=by
    unfold rieMix mixedDen
    have H:=square ht (0:ℝ) x p q
    simp only [zero_pow (by decide:(2:ℕ)≠0),zero_add] at H
    rw [H,Real.mul_rpow (by positivity) (by change 0≤dist x (center t p q)^2+M;positivity)]
    change _=t^(b-1)*(1+t)^(-(a+b))*(dist x (center t p q)^2+shiftMass t (dist p q))^(-(a+b))
    ring
  simp_rw [E]
  rw [integral_const_mul,centered hM]
  have S:=shift_scale ht (dist_pos.mpr hpq) (excess n a b) b ((n:ℝ)-a-b) (a+b) (by unfold excess;ring)
  have A:(n:ℝ)/2-(a+b)= -excess n a b:=by unfold excess;ring
  have B:b-excess n a b-1=(n:ℝ)/2-a-1:=by unfold excess;ring
  have C:(n:ℝ)-a-b=((n:ℝ)/2-a)+((n:ℝ)/2-b):=by ring
  rw [A] 
  change (t^(b-1)*(1+t)^(-(a+b)))*(M^(-excess n a b)*kernelMass n (a+b))=_
  rw [←mul_assoc,show (t^(b-1)*(1+t)^(-(a+b)))*M^(-excess n a b)=_ from S,B,C]
  unfold ray
  ring
lemma mix_fubini(a b:ℝ)(ha:0<a)(hb:0<b)(hA:a<(n:ℝ)/2)(hB:b<(n:ℝ)/2)(hs:(n:ℝ)/2<a+b)
    (p q:E n)(hpq:p≠q):
    Integrable (Function.uncurry (rieMix a b p q)) (rayMeasure.prod volume):=by
  have K:0<kernelMass n (a+b):=mass_pos hs
  have EE:0<(dist p q)^(-2*excess n a b):=rpow_pos_of_pos (dist_pos.mpr hpq) _
  apply positive_fubini
  · unfold Function.uncurry rieMix mixedDen;fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have H:0<t:=ht
    exact ae_of_all _ (fun x=>by unfold rieMix mixedDen;positivity)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [spatial_mix a b p q hpq t ht]
    exact mul_pos (mul_pos K EE) (ray_pos ht _ _)
  · have F:(fun t=>∫x:E n,rieMix a b p q t x)=ᵐ[rayMeasure] fun t=>
        kernelMass n (a+b)*(dist p q)^(-2*excess n a b)*ray ((n:ℝ)/2-a) ((n:ℝ)/2-b) t:=by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht using spatial_mix a b p q hpq t ht
    rw [integral_congr_ae F,integral_const_mul,beta_ray (sub_pos.mpr hA) (sub_pos.mpr hB)]
    exact mul_pos (mul_pos K EE) (beta_pos (sub_pos.mpr hA) (sub_pos.mpr hB))
theorem actual_riesz_convolution(a b:ℝ)(ha:0<a)(hb:0<b)(hA:a<(n:ℝ)/2)(hB:b<(n:ℝ)/2)(hs:(n:ℝ)/2<a+b)
    (p q:E n)(hpq:p≠q):
    (∫x:E n,pairRiesz a b p q x)=convCoeff n a b*(dist p q)^(-2*excess n a b):=by
  have I:=mix_fubini a b ha hb hA hB hs p q hpq
  have F:(fun t=>∫x:E n,rieMix a b p q t x)=ᵐ[rayMeasure] fun t=>
        kernelMass n (a+b)*(dist p q)^(-2*excess n a b)*ray ((n:ℝ)/2-a) ((n:ℝ)/2-b) t:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht using spatial_mix a b p q hpq t ht
  have G:(fun x:E n=>∫t,rieMix a b p q t x ∂rayMeasure)=ᵐ[volume] fun x=>pairRiesz a b p q x*beta b a:=by
    filter_upwards [volume.ae_ne p,volume.ae_ne q] with x h1 h2 using pair_feynman a b ha hb p q x h1 h2
  have J:=integral_integral_swap I
  rw [integral_congr_ae F,integral_const_mul,beta_ray (sub_pos.mpr hA) (sub_pos.mpr hB),
    integral_congr_ae G,integral_mul_const] at J
  unfold convCoeff
  have D:beta b a≠0:=(beta_pos hb ha).ne'
  rw [mul_comm _ (dist p q ^ (-2*excess n a b)), ←mul_div_assoc]
  apply (eq_div_iff D).2
  rw [←J]
  ac_rfl
theorem pairRiesz_L1(a b:ℝ)(ha:0<a)(hb:0<b)(hA:a<(n:ℝ)/2)(hB:b<(n:ℝ)/2)(hs:(n:ℝ)/2<a+b)
    (p q:E n)(hpq:p≠q):
    Integrable (pairRiesz a b p q):=by
  apply Integrable.of_integral_ne_zero
  rw [actual_riesz_convolution a b ha hb hA hB hs p q hpq,convCoeff]
  exact (mul_pos (div_pos (mul_pos (mass_pos hs) (beta_pos (sub_pos.mpr hA) (sub_pos.mpr hB))) (beta_pos hb ha))
    (rpow_pos_of_pos (dist_pos.mpr hpq) _)).ne'
theorem coeff_gamma(a b:ℝ)(ha:0<a)(hb:0<b)(hA:a<(n:ℝ)/2)(hB:b<(n:ℝ)/2)(hs:(n:ℝ)/2<a+b):
    convCoeff n a b=π^((n:ℝ)/2)*
      (Real.Gamma (excess n a b)*Real.Gamma ((n:ℝ)/2-a)*Real.Gamma ((n:ℝ)/2-b))/
      (Real.Gamma a*Real.Gamma b*Real.Gamma ((n:ℝ)-a-b)):=by
  unfold convCoeff excess beta
  rw [kernelMass_gamma n hs]
  have E:((n:ℝ)/2-a)+((n:ℝ)/2-b)=(n:ℝ)-a-b:=by ring
  rw [E,add_comm b a]
  have A:Real.Gamma a≠0:=(Gamma_pos_of_pos ha).ne'
  have B:Real.Gamma b≠0:=(Gamma_pos_of_pos hb).ne'
  have C:Real.Gamma (a+b)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  have D:Real.Gamma ((n:ℝ)-a-b)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  field_simp [A,B,C,D]
#print axioms actual_riesz_convolution
#print axioms pairRiesz_L1
#print axioms coeff_gamma
end AdS5CFT4.Protected.Shadow
