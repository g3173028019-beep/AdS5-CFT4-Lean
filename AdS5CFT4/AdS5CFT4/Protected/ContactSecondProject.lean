import AdS5CFT4.Protected.ContactSecondSlice
/-! Off-diagonal second marked contact, with the original boundary
coordinate integration performed at each fixed positive z. After
the exact centered moment cancellation the remaining t,z integral
is absolutely convergent. No Fubini swap of the unprojected critical
spin-two joint spacetime amplitude is made. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Second
open Real MeasureTheory Set Filter EinsteinShear
lemma data_read(n:ℕ):
 (data n).a=3 ∧ (data n).b=(n:ℝ)+3 ∧ (data n).p=1 ∧
 (data n).s=(n:ℝ)+6 ∧ (data n).u=(n:ℝ)+3:=by
 norm_num [data,Data.a,Data.b,Data.s,Data.u] <;>ring_nf <;>trivial
def weightT(t:ℝ):ℝ:=t/(1+t)^2
def projected(n:ℕ)(a b:E4)(t z:ℝ):ℝ:=weightT t*(∫ v:E4,joint (data n) a b t (z,v))
lemma shiftedJ(n:ℕ){z t:ℝ}(hz:0<z)(ht:0<t)(a b:E4)(u:E4):
 joint (data n) a b t (z,u+center t a b)=
  (z^(2*(data n).u-1)*t^((data n).b-1)*(1+t)^(-(data n).s))*
  weight (n+6) (z^2+shiftMass t (dist a b)) u 0:=by
 have sq:=square ht z (u+center t a b) a b
 have D:dist (u+center t a b) (center t a b)=‖u‖:=by simp [dist_eq_norm]
 have hM:0≤‖u‖^2+(z^2+shiftMass t (dist a b)):=by unfold shiftMass;positivity
 have hS:(data n).a+(data n).b=((n+6:ℕ):ℝ):=by
   rw [←Data.s,(data_read n).2.2.2.1];push_cast;rfl
 unfold joint mixedDen
 rw [sq,D,mul_rpow (by positivity) hM,hS]
 unfold weight
 rw [dist_zero_right,(data_read n).2.2.2.1,show (n:ℝ)+6=((n+6:ℕ):ℝ) by push_cast;rfl,rpow_neg hM,rpow_natCast]
 ring
lemma joint_shifted_moment(n:ℕ){z t:ℝ}(hz:0<z)(ht:0<t)(a b:E4){i j:I}(ij:i≠j):
 (∫ v:E4,num i j v a b*joint (data n) a b t (z,v))=
 -(b i-a i)*(b j-a j)*projected n a b t z:=by
 let c:=center t a b
 let M:=z^2+shiftMass t (dist a b)
 let L:=z^(2*(data n).u-1)*t^((data n).b-1)*(1+t)^(-(data n).s)
 have hM:0<M:=by unfold M;unfold shiftMass;positivity
 have hs:3<((n+6:ℕ):ℝ):=by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
 have e (v:E4):num i j (v+c) a b*joint (data n) a b t (z,v+c)=
   L*((v i+(c i-a i))*(v j+(c j-b j))*weight (n+6) M v 0):=by
   rw [show c=center t a b by rfl,shiftedJ n hz ht a b]
   unfold num;simp only [PiLp.add_apply];unfold L M;ring
 have H:=integral_add_right_eq_self (μ:=volume) (fun v:E4=>num i j v a b*joint (data n) a b t (z,v)) c
 rw [integral_congr_ae (ae_of_all _ e),integral_const_mul,shifted_moment hM hs ij] at H
 have U:=integral_add_right_eq_self (μ:=volume) (fun v:E4=>joint (data n) a b t (z,v)) c
 rw [show c=center t a b by rfl] at U
 simp_rw [shiftedJ n hz ht a b] at U
 rw [integral_const_mul] at U
 change L*((c i-a i)*(c j-b j)*(∫u:E4,weight (n+6) M u 0))=(∫v:E4,num i j v a b*joint (data n) a b t (z,v)) at H
 change L*(∫u:E4,weight (n+6) M u 0)=∫v:E4,joint (data n) a b t (z,v) at U
 have a':c i-a i=t/(1+t)*(b i-a i):=Mark.center_read a b ht i
 have b':c j-b j=(a j-b j)/(1+t):=by unfold c center;simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];field_simp [show 1+t≠0 by positivity] <;>ring
 rw [←H,a',b',projected,←U,weightT]
 field_simp [show 1+t≠0 by positivity] <;>ring
def slice(n:ℕ)(a b:E4)(i j:I)(z:ℝ):ℝ:=∫ u:E4,num i j u a b*frameDensity (data n) a b (z,u)
lemma slice_read (n:ℕ){z:ℝ}(hz:0<z)(a b:E4){i j:I}(ij:i≠j):
 beta ((n:ℝ)+3) 3*slice n a b i j z=
 -(b i-a i)*(b j-a j)*(∫t,projected n a b t z ∂rayMeasure):=by
 let L:=z^(2*(data n).u-1)
 have denA(u:E4):0<den z u a:=den_pos hz _ _
 have denB(u:E4):0<den z u b:=den_pos hz _ _
 have e (v:E4):num i j v a b*frameDensity (data n) a b (z,v)=L*core n z a b i j v:=by
   rw [frame_factor _ a b v hz,(data_read n).1,(data_read n).2.1]
   change num i j v a b*(L*((den z v a)^(-(3:ℝ))*(den z v b)^(-((n:ℝ)+3))))=_
   rw [rpow_neg (denA v).le,rpow_neg (denB v).le,show (n:ℝ)+3=((n+3:ℕ):ℝ) by push_cast;rfl,rpow_natCast]
   unfold core;norm_num;ring
 have jnt (v:E4)(t:ℝ):num i j v a b*joint (data n) a b t (z,v)=L*marked n z a b i j t v:=by
   unfold joint marked mixed L den;rw [(data_read n).1,(data_read n).2.1]
   change _= _;ring
 unfold slice;simp_rw [e];rw [integral_const_mul,mul_left_comm,feynman_shear n hz a b i j,←integral_const_mul]
 have R(t:ℝ)(ht:0<t): L*(∫u:E4,marked n z a b i j t u)=-(b i-a i)*(b j-a j)*projected n a b t z:=by
   rw [←integral_const_mul,←integral_congr_ae (ae_of_all _ (fun u=>jnt u t)),joint_shifted_moment n hz ht a b ij]
 rw [setIntegral_congr_fun (measurableSet_Ioi (a:=(0:ℝ))) (fun t ht=>R t ht),integral_const_mul]
lemma ray_weight(q r:ℝ){t:ℝ}(ht:0<t):weightT t*ray q r t=ray (q+1) (r+1) t:=by
 have h:0<1+t:=by positivity
 unfold weightT ray
 have h2:((1+t)^2)⁻¹=(1+t)^(-(2:ℝ)):=by rw [rpow_neg h.le,rpow_two]
 rw [div_eq_mul_inv,h2]
 nth_rw 1 [←rpow_one t]
 rw [show t^(1:ℝ)*(1+t)^(-(2:ℝ))*(t^(q-1)*(1+t)^(-(q+r)))=
  (t^(1:ℝ)*t^(q-1))*((1+t)^(-(2:ℝ))*(1+t)^(-(q+r))) by ring,
  ←rpow_add ht,←rpow_add h]
 congr 1 <;>ring
lemma beta_weight {q r:ℝ}(hq:0<q)(hr:0<r):
 beta (q+1) (r+1)=q*r/((q+r)*(q+r+1))*beta q r:=by
 unfold beta
 rw [Gamma_add_one hq.ne',Gamma_add_one hr.ne',show q+1+(r+1)=q+r+1+1 by ring,
   Gamma_add_one (by linarith : q+r+1≠0),Gamma_add_one (add_pos hq hr).ne']
 field_simp [(add_pos hq hr).ne',(by linarith : q+r+1≠0),(Gamma_pos_of_pos (add_pos hq hr)).ne'] <;>ring
lemma projected_depth(n:ℕ){a b:E4}(ab:a≠b){t:ℝ}(ht:0<t):
 (∫ z,projected n a b t z ∂rayMeasure)=
 frameScale (data n) (dist a b)*ray ((data n).q+1) ((data n).r+1) t:=by
 unfold projected
 rw [integral_const_mul,integrated_spatial (data n) ab ht]
 rw [mul_left_comm,ray_weight _ _ ht]
lemma projectedL1(n:ℕ){a b:E4}(ab:a≠b):
 Integrable (Function.uncurry (projected n a b)) (rayMeasure.prod rayMeasure):=by
 let d:=data n
 have pos {t z:ℝ}(ht:0<t)(hz:0<z):0<projected n a b t z:=by
    unfold projected weightT;rw [space_integral d ab ht]
    unfold fixedScale;positivity [mass_pos d.hs,shift_pos ht (dist_pos.mpr ab)]
 have H:Function.uncurry (projected n a b)=ᵐ[rayMeasure.prod rayMeasure] fun P=>
    weightT P.1*(fixedScale d P.1*(P.2^(2*d.u-1)*(shiftMass P.1 (dist a b)+P.2^2)^(-(d.u+d.p)))):=by
    have ht:∀ᵐ P:ℝ×ℝ ∂(rayMeasure.prod rayMeasure),0<P.1:=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
    filter_upwards [ht] with P hP
    unfold Function.uncurry projected;rw [space_integral d ab hP]
 have M: AEStronglyMeasurable (Function.uncurry (projected n a b)) (rayMeasure.prod rayMeasure):=by
   apply AEStronglyMeasurable.congr _ H.symm
   apply Measurable.aestronglyMeasurable;unfold fixedScale weightT shiftMass;fun_prop
 apply (integrable_prod_iff M).mpr
 constructor
 · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
   apply Integrable.of_integral_ne_zero
   change (∫z,projected n a b t z ∂rayMeasure)≠0
   rw [projected_depth n ab ht]
   exact (mul_pos (frameScale_pos d (dist_pos.mpr ab)) (ray_pos ht _ _)).ne'
 · apply Integrable.of_integral_ne_zero
   change (∫ t,(∫ z,‖projected n a b t z‖ ∂rayMeasure) ∂rayMeasure)≠0
   have E:{t:ℝ}→0<t→(∫ z,‖projected n a b t z‖ ∂rayMeasure)=
      frameScale d (dist a b)*ray (d.q+1) (d.r+1) t:=by
      intro t ht;rw [←projected_depth n ab ht]
      apply setIntegral_congr_fun (measurableSet_Ioi (a:=(0:ℝ)));intro z hz;exact Real.norm_of_nonneg (pos ht hz).le
   rw [setIntegral_congr_fun (measurableSet_Ioi (a:=(0:ℝ))) (fun t ht=>E ht),integral_const_mul,beta_ray (by linarith [d.hq]) (by linarith [d.hr])]
   exact (mul_pos (frameScale_pos d (dist_pos.mpr ab)) (beta_pos (by linarith [d.hq]) (by linarith [d.hr]))).ne'
set_option maxHeartbeats 450000 in
theorem iterated_mark(n:ℕ){a b:E4}(ab:a≠b){i j:I}(ij:i≠j):
 Integrable (slice n a b i j) rayMeasure ∧
 (∫z,slice n a b i j z ∂rayMeasure)=
 -(b i-a i)*(b j-a j)*((data n).q*(data n).r/(((data n).q+(data n).r)*((data n).q+(data n).r+1)))*
 contactCoefficient (data n)*(dist a b)^(-2*(data n).p):=by
 let d:=data n
 let B:=beta d.b d.a
 have hB:0<B:=beta_pos d.hb d.ha
 have H (z:ℝ)(hz:0<z):slice n a b i j z=
    (-(b i-a i)*(b j-a j)/B)*(∫t,projected n a b t z ∂rayMeasure):=by
   have E:=slice_read n hz a b ij
   have BB:B=beta ((n:ℝ)+3) 3:=by unfold B d;rw [(data_read n).1,(data_read n).2.1]
   rw [←BB] at E
   field_simp [hB.ne']
   linear_combination E
 have L:Integrable (fun z=>∫t,projected n a b t z ∂rayMeasure) rayMeasure:=(projectedL1 n ab).integral_prod_right
 constructor
 · exact (L.const_mul (-(b i-a i)*(b j-a j)/B)).congr ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun z hz=>(H z hz).symm)
 · rw [setIntegral_congr_fun (measurableSet_Ioi (a:=(0:ℝ))) H,integral_const_mul,←integral_integral_swap (projectedL1 n ab),
     setIntegral_congr_fun (measurableSet_Ioi (a:=(0:ℝ))) (fun t ht=>projected_depth n ab ht),integral_const_mul,beta_ray (by linarith [d.hq]) (by linarith [d.hr]),beta_weight d.hq d.hr]
   have C:B*(contactCoefficient d*(dist a b)^(-2*d.p))=frameScale d (dist a b)*beta d.q d.r:=by
      unfold B;rw [←contact_at_infinity d ab];exact frame_equation d ab
   let R:=-(b i-a i)*(b j-a j)
   let F:=d.q*d.r/((d.q+d.r)*(d.q+d.r+1))
   change R/B*(frameScale d (dist a b)*(F*beta d.q d.r))=R*F*contactCoefficient d*(dist a b)^(-2*d.p)
   rw [show R/B*(frameScale d (dist a b)*(F*beta d.q d.r))=R*F*(frameScale d (dist a b)*beta d.q d.r)/B by ring,←C]
   field_simp [hB.ne']
end AdS5CFT4.Protected.Witten.Contact.Second
#print axioms AdS5CFT4.Protected.Witten.Contact.Second.iterated_mark
