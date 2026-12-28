import AdS5CFT4.Protected.ContactMarkedMoment
/-! Actual first moment of the original bulk contact measure. The
reflection x↦2center−x returns its barycenter in every component.
The remaining parameter integral is an ordinary beta moment. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Mark
open Real MeasureTheory Set Filter
variable {n:ℕ}
lemma spatialL1(d:Data n){x y:E n}(xy:x≠y){t z:ℝ}(ht:0<t)(hz:0<z):
 Integrable (fun v:E n=>joint d x y t (z,v)):=by
 apply Integrable.of_integral_ne_zero
 rw [space_integral d xy ht]
 unfold fixedScale
 positivity [mass_pos d.hs,shift_pos ht (dist_pos.mpr xy)]
lemma mark_bulkL1(d:Data n)(h:1/2<d.p){x y:E n}(xy:x≠y)(i:Fin n){t:ℝ}(ht:0<t):
 Integrable (marked d x y i t) (halfSpace n):=by
 apply (bulk_integrable (halfShift d h) xy ht).mono'
 · apply Measurable.aestronglyMeasurable;unfold marked joint mixedDen;fun_prop
 · have hz:∀ᵐ Z:Point n ∂halfSpace n,0<Z.1:=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
   filter_upwards [hz] with Z hZ;exact major d h x y i ht hZ Z.2
lemma reflect (d:Data n){x y:E n}{t z:ℝ}(ht:0<t)(v:E n):
 joint d x y t (z,(2:ℝ) • center t x y-v)=joint d x y t (z,v):=by
 unfold joint mixedDen
 rw [square ht,square ht]
 have eq:(2:ℝ) • center t x y-v-center t x y= -(v-center t x y):=by module
 rw [dist_eq_norm,eq,norm_neg,←dist_eq_norm]
lemma center_read (x y:E n){t:ℝ}(ht:0<t)(i:Fin n):
 center t x y i-x i=t/(1+t)*(y i-x i):=by
 simp [center,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
 field_simp [show 1+t≠0 by positivity] <;>ring
lemma mark_spatial(d:Data n)(h:1/2<d.p){x y:E n}(xy:x≠y)(i:Fin n){t z:ℝ}(ht:0<t)(hz:0<z):
 (∫ v:E n,marked d x y i t (z,v))=t/(1+t)*(y i-x i)*(∫ v:E n,joint d x y t (z,v)):=by
 have H:Integrable (fun v:E n=>marked d x y i t (z,v)):=by
   apply (spatialL1 (halfShift d h) xy ht hz).mono'
   · apply Measurable.aestronglyMeasurable;unfold marked joint mixedDen;fun_prop
   · exact ae_of_all _ (fun v=>major d h x y i ht hz v)
 have e (v:E n):
    marked d x y i t (z,(2:ℝ) • center t x y-v)=
    2*(center t x y i-x i)*joint d x y t (z,v)-marked d x y i t (z,v):=by
   unfold marked;rw [reflect d ht]
   simp [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul];ring
 have E:=integral_sub_left_eq_self (fun v:E n=>marked d x y i t (z,v)) volume ((2:ℝ) • center t x y)
 simp_rw [e] at E
 rw [integral_sub ((spatialL1 d xy ht hz).const_mul _) H,integral_const_mul,center_read x y ht i] at E
 linarith
lemma mark_bulk(d:Data n)(h:1/2<d.p){x y:E n}(xy:x≠y)(i:Fin n){t:ℝ}(ht:0<t):
 (∫ Z,marked d x y i t Z ∂halfSpace n)=
 (y i-x i)*frameScale d (dist x y)*(t/(1+t)*ray d.q d.r t):=by
 rw [integral_prod _ (mark_bulkL1 d h xy i ht)]
 calc _=∫ z,t/(1+t)*(y i-x i)*(∫ v:E n,joint d x y t (z,v)) ∂rayMeasure :=by
           apply setIntegral_congr_fun measurableSet_Ioi;intro z hz
           exact mark_spatial d h xy i ht hz
      _=_:=by rw [integral_const_mul,integrated_spatial d xy ht];ring
lemma ray_mark(q r:ℝ){t:ℝ}(ht:0<t):
 t/(1+t)*ray q r t=ray (q+1) r t:=by
 have h1:0<1+t:=by positivity
 unfold ray
 rw [div_eq_mul_inv,←rpow_neg_one]
 nth_rw 1 [←rpow_one t]
 rw [show t^(1:ℝ)*(1+t)^(-1:ℝ)*(t^(q-1)*(1+t)^(-(q+r)))=
   (t^(1:ℝ)*t^(q-1))*((1+t)^(-1:ℝ)*(1+t)^(-(q+r))) by ring,
   ←rpow_add ht,←rpow_add h1]
 congr 1 <;>ring
lemma beta_mark {q r:ℝ}(hq:0<q)(hr:0<r):
 beta (q+1) r=(q/(q+r))*beta q r:=by
 unfold beta;rw [Gamma_add_one hq.ne',show q+1+r=q+r+1 by ring,Gamma_add_one (add_pos hq hr).ne']
 field_simp [(add_pos hq hr).ne',(Gamma_pos_of_pos (add_pos hq hr)).ne'] <;>ring
theorem actual_mark(d:Data n)(h:1/2<d.p){x y:E n}(xy:x≠y)(i:Fin n):
 (∫ Z,(Z.2 i-x i)*frameDensity d x y Z ∂halfSpace n)=
 (y i-x i)*(d.q/(d.q+d.r))*contactCoefficient d*(dist x y)^(-2*d.p):=by
 let B:=beta d.b d.a
 have hB:0<B:=beta_pos d.hb d.ha
 have H:=integral_integral_swap (markedL1 d h xy i)
 have hz:∀ᵐ Z:Point n ∂halfSpace n,0<Z.1:=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
 have ht:∀ᵐ t:ℝ ∂rayMeasure,0<t:=ae_restrict_mem (μ:=volume) measurableSet_Ioi
 have e (Z:Point n)(hZ:0<Z.1):(∫ t,marked d x y i t Z ∂rayMeasure)=
    B*((Z.2 i-x i)*frameDensity d x y Z):=by
    unfold marked;rw [integral_const_mul,feed d x y Z.2 hZ];unfold B;ring
 have f (t:ℝ)(ht:0<t):(∫ Z,marked d x y i t Z ∂halfSpace n)=
    ((y i-x i)*frameScale d (dist x y))*ray (d.q+1) d.r t:=by
    rw [mark_bulk d h xy i ht,ray_mark d.q d.r ht]
 rw [integral_congr_ae (ht.mono f),integral_const_mul,beta_ray (by linarith [d.hq]) d.hr,
   integral_congr_ae (hz.mono e),integral_const_mul,beta_mark d.hq d.hr] at H
 -- Use the independently evaluated, positive unmarked contact.
 have C':B*(contactCoefficient d*(dist x y)^(-2*d.p))=frameScale d (dist x y)*beta d.q d.r:=by
   unfold B;rw [←contact_at_infinity d xy];exact frame_equation d xy
 apply mul_left_cancel₀ hB.ne'
 linear_combination -H-(y i-x i)*(d.q/(d.q+d.r))*C'
end AdS5CFT4.Protected.Witten.Contact.Mark
#print axioms AdS5CFT4.Protected.Witten.Contact.Mark.actual_mark
