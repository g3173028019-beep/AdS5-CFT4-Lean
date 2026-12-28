import AdS5CFT4.Protected.ContactParameters

/-! # Convergent non-extremal scalar contact integral with one insertion at infinity
The weighted dimension enters only through the real Gaussian mass and z^(-(n+1)).
All joint measures and changes of integration order come with integrability certificates. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact
open Real MeasureTheory Set Filter
open scoped Topology
variable {n : ℕ}
abbrev Point (n : ℕ) := ℝ×E n
abbrev halfSpace (n : ℕ) : Measure (Point n) := rayMeasure.prod volume

def joint (d : Data n) (x y : E n) (t : ℝ) (Z : Point n) :=
  Z.1^(2*d.u-1)*mixedDen (Z.1^2+dist Z.2 x^2) (Z.1^2+dist Z.2 y^2) d.a d.b t

def fixedScale (d : Data n) (t : ℝ) := t^(d.b-1)*(1+t)^(-d.s)*kernelMass n d.s
def frameScale (d : Data n) (L : ℝ) := (1/2)*kernelMass n d.s*beta d.u d.p*L^(-2*d.p)

lemma space_integral (d : Data n) {x y : E n} (hxy : x≠y) {t : ℝ} (ht : 0<t) (z : ℝ) :
    (∫ v:E n,joint d x y t (z,v))=fixedScale d t*
      (z^(2*d.u-1)*(shiftMass t (dist x y)+z^2)^(-(d.u+d.p))) := by
  let M:=shiftMass t (dist x y)
  have hM : 0<M:=shift_pos ht (dist_pos.mpr hxy)
  have hzm : 0<z^2+M:=by positivity
  let k:=z^(2*d.u-1)*t^(d.b-1)*(1+t)^(-d.s)
  have he (v:E n) : joint d x y t (z,v)=k*(dist v (center t x y)^2+(z^2+M))^(-d.s) := by
    unfold joint mixedDen;rw [square ht,mul_rpow (by positivity) (by change 0≤dist v _^2+(z^2+M);positivity)]
    change z^_*(t^_*((1+t)^(-d.s)*_))=_;dsimp only [k,M,Data.s];ring
  simp_rw [he];rw [integral_const_mul,centered hzm,d.radial]
  unfold fixedScale k;change _= _*(z^_*(M+z^2)^_);rw [add_comm M];ring

lemma integrated_spatial (d : Data n) {x y : E n} (hxy : x≠y) {t : ℝ} (ht : 0<t) :
    (∫ z, (∫ v:E n,joint d x y t (z,v)) ∂rayMeasure)=frameScale d (dist x y)*ray d.q d.r t := by
  simp_rw [space_integral d hxy ht];rw [integral_const_mul,radial_power d.hu d.hp (shift_pos ht (dist_pos.mpr hxy))]
  have e:=shift_scale ht (dist_pos.mpr hxy) d.p d.b d.c d.s d.bal
  have hq : d.b-d.p-1=d.q-1 := by unfold Data.b;ring
  rw [hq] at e
  unfold fixedScale frameScale ray
  change _= _ * (t^(d.q-1)*(1+t)^(-d.c))
  linear_combination kernelMass n d.s*beta d.u d.p/2 * e

lemma frameScale_pos (d : Data n) {L : ℝ} (hL : 0<L) : 0<frameScale d L := by
  unfold frameScale;exact mul_pos (mul_pos (mul_pos (by norm_num) (mass_pos d.hs)) (beta_pos d.hu d.hp))
    (rpow_pos_of_pos hL _)

lemma ray_pos {t : ℝ} (ht : 0<t) (u v : ℝ) : 0<ray u v t := by unfold ray;positivity

section Fubini
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
lemma positive_fubini (f : X→Y→ℝ) (hm : Measurable (Function.uncurry f))
    (hn : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν,0≤f x y) (hsec : ∀ᵐ x ∂μ, 0<∫ y,f x y ∂ν)
    (htot : 0<∫ x,(∫ y,f x y ∂ν) ∂μ) : Integrable (Function.uncurry f) (μ.prod ν) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr;constructor
  · filter_upwards [hsec] with x hx;exact Integrable.of_integral_ne_zero hx.ne'
  · apply (Integrable.of_integral_ne_zero htot.ne').congr
    filter_upwards [hn] with x hx
    apply integral_congr_ae;filter_upwards [hx] with y hy;exact (Real.norm_of_nonneg hy).symm
end Fubini

lemma joint_nonneg (d : Data n) (x y : E n) {t z : ℝ} (ht : 0<t) (hz : 0<z) (v : E n) :
    0≤joint d x y t (z,v) := by unfold joint mixedDen;positivity

lemma bulk_integrable (d : Data n) {x y : E n} (hxy : x≠y) {t : ℝ} (ht : 0<t) :
    Integrable (joint d x y t) (halfSpace n) := by
  apply positive_fubini (fun z v=>joint d x y t (z,v))
  · unfold joint mixedDen Function.uncurry;fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    exact ae_of_all _ (fun v=>joint_nonneg d x y ht hz v)
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    rw [space_integral d hxy ht]
    have hm:=shift_pos ht (dist_pos.mpr hxy);have hk:=mass_pos d.hs
    unfold fixedScale;change 0<z at hz;positivity
  · rw [integrated_spatial d hxy ht];exact mul_pos (frameScale_pos d (dist_pos.mpr hxy)) (ray_pos ht _ _)

lemma bulk_integral (d : Data n) {x y : E n} (hxy : x≠y) {t : ℝ} (ht : 0<t) :
    (∫ Z,joint d x y t Z ∂(halfSpace n))=frameScale d (dist x y)*ray d.q d.r t := by
  rw [integral_prod _ (bulk_integrable d hxy ht)];exact integrated_spatial d hxy ht

lemma parameter_integral (d : Data n) {x y : E n} (hxy : x≠y) :
    (∫ t,(∫ Z,joint d x y t Z ∂(halfSpace n)) ∂rayMeasure)=frameScale d (dist x y)*beta d.q d.r := by
  calc _=∫ t,frameScale d (dist x y)*ray d.q d.r t ∂rayMeasure := by
          apply setIntegral_congr_fun measurableSet_Ioi;intro t ht;exact bulk_integral d hxy ht
       _=_ := by rw [integral_const_mul,beta_ray d.hq d.hr]

lemma all_integrable (d : Data n) {x y : E n} (hxy : x≠y) :
    Integrable (Function.uncurry (joint d x y)) (rayMeasure.prod (halfSpace n)) := by
  apply positive_fubini
  · unfold joint mixedDen Function.uncurry;fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    have hz : ∀ᵐ Z : Point n ∂(halfSpace n),0<Z.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
    filter_upwards [hz] with Z hZ;exact joint_nonneg d x y ht hZ Z.2
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw [bulk_integral d hxy ht];exact mul_pos (frameScale_pos d (dist_pos.mpr hxy)) (ray_pos ht _ _)
  · rw [parameter_integral d hxy];exact mul_pos (frameScale_pos d (dist_pos.mpr hxy)) (beta_pos d.hq d.hr)


/-- Genuine position-space product of two propagators and the third leg inserted at infinity.
The last factor is the exact infinite-boundary leg; the first is the AdS volume density. -/
def frameDensity (d : Data n) (x y : E n) (Z : Point n) :=
  Z.1^(-((n:ℝ)+1))*Kraw d.a Z.1 Z.2 x*Kraw d.b Z.1 Z.2 y*Z.1^d.c

def frameIntegral (d : Data n) (x y : E n) := ∫ Z,frameDensity d x y Z ∂(halfSpace n)

lemma frame_factor (d : Data n) (x y v : E n) {z : ℝ} (hz : 0<z) :
    frameDensity d x y (z,v)=z^(2*d.u-1)*
       ((z^2+dist v x^2)^(-d.a)*(z^2+dist v y^2)^(-d.b)) := by
  have hx : 0<z^2+dist v x^2 := by positivity
  have hy : 0<z^2+dist v y^2 := by positivity
  have h := d.volume
  have hzpow : z^(-((n:ℝ)+1))*z^d.a*z^d.b*z^d.c=z^(2*d.u-1) := by
    rw [←rpow_add hz,←rpow_add hz,←rpow_add hz];congr 1;linarith
  unfold frameDensity
  rw [scalarBulkKernel_formula _ hz,scalarBulkKernel_formula _ hz,
    add_comm (dist v x^2),add_comm (dist v y^2),div_rpow hz.le hx.le,div_rpow hz.le hy.le,
    rpow_neg hx.le,rpow_neg hy.le,←hzpow];ring

lemma feed (d : Data n) (x y v : E n) {z : ℝ} (hz : 0<z) :
    (∫ t,joint d x y t (z,v) ∂rayMeasure)=beta d.b d.a*frameDensity d x y (z,v) := by
  unfold joint;rw [integral_const_mul,feynman (by positivity) (by positivity) d.ha d.hb,frame_factor d x y v hz];ring

theorem frame_equation (d : Data n) {x y : E n} (hxy : x≠y) :
    beta d.b d.a*frameIntegral d x y=frameScale d (dist x y)*beta d.q d.r := by
  calc _=∫ Z,(∫ t,joint d x y t Z ∂rayMeasure) ∂(halfSpace n) := by
          rw [frameIntegral,←integral_const_mul];apply integral_congr_ae
          have hz : ∀ᵐ Z : Point n ∂(halfSpace n),0<Z.1 :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
          filter_upwards [hz] with Z hZ;exact (feed d x y Z.2 hZ).symm
       _=∫ t,(∫ Z,joint d x y t Z ∂(halfSpace n)) ∂rayMeasure := (integral_integral_swap (all_integrable d hxy)).symm
       _=_ := parameter_integral d hxy

def contactCoefficient (d : Data n) :=
  π^((n:ℝ)/2)/2*(Gamma d.u*Gamma d.p*Gamma d.q*Gamma d.r)/(Gamma d.a*Gamma d.b*Gamma d.c)

/-- Convergent D-function at x₃=∞ for all positive pair weights and Δsum>n, with the full
π^(n/2)/2 times four-gamma numerator. No continuation, regularization or assumed Witten integral. -/
theorem contact_at_infinity (d : Data n) {x y : E n} (hxy : x≠y) :
    frameIntegral d x y=contactCoefficient d*(dist x y)^(-2*d.p) := by
  apply mul_left_cancel₀ (beta_pos d.hb d.ha).ne'
  rw [frame_equation d hxy,frameScale,kernelMass_gamma n d.hs,contactCoefficient,beta,beta,beta]
  have hs : d.b+d.a=d.s := add_comm .. 
  have hC : d.q+d.r=d.c := rfl
  have hU : d.s-(n:ℝ)/2=d.u+d.p := by linarith [d.radial]
  rw [hs,hC,hU]
  have ga := (Gamma_pos_of_pos d.ha).ne'
  have gb := (Gamma_pos_of_pos d.hb).ne'
  have gc := (Gamma_pos_of_pos (add_pos d.hq d.hr)).ne'
  have gs := (Gamma_pos_of_pos (show 0<d.s by linarith [d.hs,show 0≤(n:ℝ)/2 by positivity])).ne'
  have gu := (Gamma_pos_of_pos (add_pos d.hu d.hp)).ne'
  field_simp [ga,gb,gc,gs,gu] <;> ring

theorem frame_integrable (d : Data n) {x y : E n} (hxy : x≠y) : Integrable (frameDensity d x y) (halfSpace n) := by
  apply Integrable.of_integral_ne_zero
  change frameIntegral d x y≠0;rw [contact_at_infinity d hxy]
  have hp : 0<contactCoefficient d := by
    have hc : 0<Gamma d.c:=Gamma_pos_of_pos (add_pos d.hq d.hr)
    exact div_pos (mul_pos (div_pos (rpow_pos_of_pos pi_pos _) (by norm_num))
      (mul_pos (mul_pos (mul_pos (Gamma_pos_of_pos d.hu) (Gamma_pos_of_pos d.hp))
        (Gamma_pos_of_pos d.hq)) (Gamma_pos_of_pos d.hr)))
      (mul_pos (mul_pos (Gamma_pos_of_pos d.ha) (Gamma_pos_of_pos d.hb)) hc)
  exact (mul_pos hp (rpow_pos_of_pos (dist_pos.mpr hxy) _)).ne'



end AdS5CFT4.Protected.Witten.Contact
#print axioms AdS5CFT4.Protected.Witten.Contact.contact_at_infinity
