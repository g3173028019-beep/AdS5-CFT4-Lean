import AdS5CFT4.Protected.ShearSourceContinuity
import AdS5CFT4.Protected.EinsteinShearExchange
/-! # Recover the actual partially Fourier-unresolved BF source by Abel inversion
An independent four-dimensional integral already gives its complete
zero-mode as a function of the true bulk height. Slicing a pair of equal
transverse position gives a two-dimensional Abel tail, with its literal π
Jacobian, so one derivative recovers the unsmeared shear density. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ShearSlice
open Real Set Filter MeasureTheory Contact EinsteinShear
open scoped Topology
private lemma squareImage (w:ℝ):(fun s:ℝ=>w+s^2) '' (Ioi 0)=Ioi w:=by
  ext x;constructor
  · rintro ⟨s,hs,rfl⟩;change w<w+s^2;have S:0<s:=hs;linarith only [sq_pos_of_pos S]
  · intro h;have xw:0<x-w:=sub_pos.mpr h
    refine ⟨√(x-w),sqrt_pos.mpr xw,?_⟩;change w+√(x-w)^2=x;rw [sq_sqrt xw.le];ring
theorem transverse_tail (f:ℝ→ℝ) (w:ℝ):
    (∫ p:Plane,f (w+n2 p))=π*∫ x in Ioi w,f x:=by
  have H:=integral_image_eq_integral_abs_deriv_smul (s:=Ioi (0:ℝ)) (f:=fun s:ℝ=>w+s^2) measurableSet_Ioi
    (fun s _=>((hasDerivAt_pow 2 s).const_add w).hasDerivWithinAt)
    (by intro x hx y hy e;have X:0<x:=hx;have Y:0<y:=hy;change w+x^2=w+y^2 at e;nlinarith) f
  rw [squareImage] at H
  rw [←integral_comp_polarCoord_symm,polarCoord_target]
  have E (p:Plane):p.1 • f (w+n2 (polarCoord.symm p))=(p.1*f (w+p.1^2))*(fun _:ℝ=>1) p.2:=by
    simp only [n2,polarCoord_symm_apply,smul_eq_mul,mul_one,mul_pow,←mul_add,cos_sq_add_sin_sq]
  simp_rw [E]
  rw [Measure.volume_eq_prod,setIntegral_prod_mul (μ:=volume) (ν:=volume) (fun s:ℝ=>s*f (w+s^2)) (fun _:ℝ=>1),integral_const]
  simp only [measureReal_restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul,mul_one];rw [volume_real_Ioo_of_le (by linarith [pi_pos])]
  have Q:(∫ x in Ioi w,f x)=2*(∫ s in Ioi (0:ℝ),s*f (w+s^2)):=by
    rw [H,←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro s hs;change 0<s at hs
    simp [abs_of_pos hs,mul_assoc]
  rw [Q];ring
def tag (t:ℝ):=t^3/(1+t)^8
def massShift (p t:ℝ):=t*p/(1+t)^2
def factor (k:ℕ) (p w t:ℝ):=tag t/(w+massShift p t)^k
def mean (k:ℕ) (p w:ℝ):=∫ t,factor k p w t ∂rayMeasure
def V (a b:Plane):=vertex 0 1 (pack a (0,0)) (pack b (0,0))
lemma tail_identity {w:ℝ} (hw:0<w) (a b:Plane):
    (∫ v in Ioi w,spec a b v)=V a b/π*mean 4 (d2 a b) w:=by
  let z:=√w;have h:0<z:=sqrt_pos.mpr hw;have Z:z^2=w:=sq_sqrt hw.le
  have T:=true_plane_total h a b (0,0)
  rw [true_source h (by decide:(0:Fin 4)≠1)] at T
  have L (p:Plane):actual z a b (0,0) p=z*spec a b (w+n2 p):=by rw [radial_slice h,Z];simp [d2,n2]
  have D:dist (pack a (0,0)) (pack b (0,0))^2=d2 a b:=by simp [dist4,d2]
  have R:shapeZ (d2 a b) z=z*mean 4 (d2 a b) w:=by
    unfold shapeZ mean;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with t;unfold shape factor tag massShift;rw [Z];ring
  simp_rw [L] at T;rw [D,integral_const_mul,transverse_tail,R] at T
  change z*(π*(∫ v in Ioi w,spec a b v))=V a b*(z*mean 4 (d2 a b) w) at T
  field_simp [pi_ne_zero];exact (mul_left_cancel₀ h.ne' (by linear_combination T))

lemma tag_L1:Integrable tag rayMeasure:=by
  have H:=beta_ray (by norm_num : 0<(4:ℝ)) (by norm_num : 0<(4:ℝ))
  have E (t:ℝ):tag t=ray 4 4 t:=by norm_num [tag,ray,rpow_neg_eq_inv_rpow,div_eq_mul_inv]
  apply Integrable.of_integral_ne_zero;simp_rw [E,H];exact (beta_pos (by norm_num) (by norm_num)).ne'
lemma factorL1 {w p:ℝ} (hw:0<w) (hp:0≤p) (k:ℕ):Integrable (factor k p w) rayMeasure:=by
  apply (tag_L1.div_const (w^k)).mono'
    (by apply Measurable.aestronglyMeasurable;unfold factor tag massShift;fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  change 0<t at ht
  have T:0<tag t:=by unfold tag;positivity
  have M:0 ≤ massShift p t:=by unfold massShift;positivity
  unfold factor;rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left T.le (pow_pos hw _) (pow_le_pow_left₀ hw.le (by linarith) _)
lemma mean_pos {p w:ℝ} (hp:0≤p) (hw:0<w) (k:ℕ):0 < mean k p w:=by
  have good {t:ℝ} (ht:0<t):0<factor k p w t:=by unfold factor tag massShift;positivity
  have pos:0≤ᵐ[rayMeasure] factor k p w:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht using (good ht).le
  apply (integral_pos_iff_support_of_nonneg_ae pos (factorL1 hw hp k)).2
  have sub:Ioi (0:ℝ)⊆Function.support (factor k p w):=fun t ht=>(good ht).ne'
  apply lt_of_lt_of_le _ (measure_mono sub);change 0<volume.restrict (Ioi (0:ℝ)) (Ioi 0)
  simp [Measure.restrict_apply measurableSet_Ioi]
end AdS5CFT4.Protected.Witten.ShearSlice
#print axioms AdS5CFT4.Protected.Witten.ShearSlice.tail_identity
