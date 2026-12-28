import AdS5CFT4.Protected.ContactFrame
/-! First coordinate moment of the genuine Witten contact frame.
The derivative insertion changes the convergence condition: p>1/2
is sufficient for a mark based at the first finite boundary point.
Use a genuinely integrable half-shifted scalar contact as a majorant;
the exact conditional moment then follows by a Euclidean reflection,
not by differentiating an unregularized divergent contact integral. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Mark
open Real MeasureTheory Set Filter
variable {n:ℕ}
def halfShift (d:Data n)(h:1/2<d.p):Data n:=
 ⟨d.p-1/2,d.q+1/2,d.r,by linarith,by linarith [d.hq],d.hr,by linarith [d.total]⟩
lemma shift_read (d:Data n)(h:1/2<d.p):
 (halfShift d h).a=d.a-1/2 ∧ (halfShift d h).b=d.b ∧
 (halfShift d h).u=d.u ∧ (halfShift d h).s=d.s-1/2:=by
 unfold halfShift Data.a Data.b Data.u Data.s Data.a Data.b;refine ⟨?_,?_,?_,?_⟩ <;>ring
def marked (d:Data n)(x y:E n)(i:Fin n)(t:ℝ)(Z:Point n):ℝ:=(Z.2 i-x i)*joint d x y t Z
lemma major (d:Data n)(h:1/2<d.p)(x y:E n)(i:Fin n){t z:ℝ}(ht:0<t)(hz:0<z)(v:E n):
 ‖marked d x y i t (z,v)‖≤joint (halfShift d h) x y t (z,v):=by
 let M:=z^2+dist v x^2+t*(z^2+dist v y^2)
 have hM:0<M:=by unfold M;positivity
 have co:|v i-x i|≤sqrt M:=by
   have a:=PiLp.norm_apply_le (v-x) i
   change |v i-x i|≤‖v-x‖ at a
   apply a.trans
   rw [←dist_eq_norm]
   apply (Real.le_sqrt (dist_nonneg) (by positivity)).mpr
   unfold M
   linarith [sq_nonneg z,mul_nonneg ht.le (show 0≤z^2+dist v y^2 by positivity)]
 have fac:0≤z^(2*d.u-1)*t^(d.b-1)*M^(-d.s):=by positivity
 have eq (e:Data n):joint e x y t (z,v)=z^(2*e.u-1)*t^(e.b-1)*M^(-e.s):=by
   unfold joint mixedDen M Data.s;dsimp;ring
 rw [marked,Real.norm_eq_abs,abs_mul,abs_of_nonneg (joint_nonneg d x y ht hz v),eq d,eq (halfShift d h)]
 rcases shift_read d h with ⟨_,db,du,ds⟩
 rw [db,du,ds]
 calc _≤sqrt M*(z^(2*d.u-1)*t^(d.b-1)*M^(-d.s)):=mul_le_mul_of_nonneg_right co fac
      _=_:=by rw [sqrt_eq_rpow]; rw [show M^(1/2:ℝ)*(z^(2*d.u-1)*t^(d.b-1)*M^(-d.s))=(z^(2*d.u-1)*t^(d.b-1))*(M^(1/2:ℝ)*M^(-d.s)) by ring,←rpow_add hM];congr 2;ring
lemma markedL1 (d:Data n)(h:1/2<d.p){x y:E n}(xy:x≠y)(i:Fin n):
 Integrable (Function.uncurry (marked d x y i)) (rayMeasure.prod (halfSpace n)):=by
 apply (all_integrable (halfShift d h) xy).mono'
 · apply Measurable.aestronglyMeasurable;unfold Function.uncurry marked joint mixedDen;fun_prop
 · have ht:∀ᵐ P:ℝ×Point n ∂(rayMeasure.prod (halfSpace n)),0<P.1:=
     Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
   have hz:∀ᵐ Z:Point n ∂halfSpace n,0<Z.1:=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
   have h2:= (Measure.quasiMeasurePreserving_snd (μ:=rayMeasure) (ν:=halfSpace n)).ae hz
   filter_upwards [ht,h2] with P hP hZ
   exact major d h x y i hP hZ P.2.2
lemma markedFrameL1 (d:Data n)(h:1/2<d.p){x y:E n}(xy:x≠y)(i:Fin n):
 Integrable (fun Z=>(Z.2 i-x i)*frameDensity d x y Z) (halfSpace n):=by
 apply (frame_integrable (halfShift d h) xy).mono'
 · apply Measurable.aestronglyMeasurable;unfold frameDensity Kraw;fun_prop
 · have hz:∀ᵐ Z:Point n ∂halfSpace n,0<Z.1:=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
   filter_upwards [hz] with Z hZ
   rcases shift_read d h with ⟨da,db,du,_⟩
   let A:=Z.1^2+dist Z.2 x^2
   let B:=Z.1^2+dist Z.2 y^2
   have hA:0<A:=by unfold A;positivity
   have hB:0<B:=by unfold B;positivity
   have co:|Z.2 i-x i|≤sqrt A:=by
     have a:=PiLp.norm_apply_le (Z.2-x) i
     change |Z.2 i-x i|≤‖Z.2-x‖ at a
     apply a.trans
     rw [←dist_eq_norm]
     apply (Real.le_sqrt dist_nonneg (by positivity)).mpr
     unfold A;linarith [sq_nonneg Z.1]
   rw [Real.norm_eq_abs,abs_mul,frame_factor d x y Z.2 hZ,frame_factor (halfShift d h) x y Z.2 hZ,da,db,du]
   change |Z.2 i-x i| *|Z.1^(2*d.u-1)*(A^(-d.a)*B^(-d.b))|≤Z.1^(2*d.u-1)*(A^(-(d.a-1/2))*B^(-d.b))
   rw [abs_of_nonneg (show 0≤Z.1^(2*d.u-1)*(A^(-d.a)*B^(-d.b)) by positivity)]
   calc _≤sqrt A*(Z.1^(2*d.u-1)*(A^(-d.a)*B^(-d.b))):=mul_le_mul_of_nonneg_right co (by positivity)
        _=_:=by rw [sqrt_eq_rpow,show -(d.a-1/2)=1/2+(-d.a) by ring,rpow_add hA];ring
end AdS5CFT4.Protected.Witten.Contact.Mark
#print axioms AdS5CFT4.Protected.Witten.Contact.Mark.markedL1
#print axioms AdS5CFT4.Protected.Witten.Contact.Mark.markedFrameL1
