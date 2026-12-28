import AdS5CFT4.Protected.ShearSourceSlice
import AdS5CFT4.Gauge.ShearPlaneMeasure
/-! # Source regularity for Abel recovery from the four-dimensional shear
Interior continuity is obtained by a signed dominated integral. No
smoothness of the already-integrated physical tensor is presumed. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ShearSlice
open Real Set Filter MeasureTheory Contact
open scoped Topology
private lemma dpos (v a:Plane):0≤d2 v a:=by unfold d2;positivity
private lemma hpos {w:ℝ} (h:0<w) (v a:Plane):0<w+d2 v a:=add_pos_of_pos_of_nonneg h (dpos ..)
private def wt (w:ℝ) (a v:Plane):=((w+d2 v a)^4)⁻¹
private lemma wtL1 {w:ℝ} (h:0<w) (a:Plane):Integrable (wt w a):=by
  let f:=fun p:Plane=>1/(w+(p.1^2+p.2^2))^(3+1)
  have F:0<∫ p,f p:=by
    rw [show (∫ p,f p)=_ from AdS5CFT4.Gauge.ShearPlane.plane_mass h (by decide:0<3)]
    positivity
  apply Integrable.of_integral_ne_zero
  have E (v:Plane):wt w a v=f (v+(-a)):=by simp [wt,d2,f,sub_eq_add_neg]
  simp_rw [E,integral_add_right_eq_self];exact F.ne'
private lemma nbound {w:ℝ} (h:0<w) (a b v:Plane):
    w*|numerator a b v|≤2*((w+d2 v a)*(w+d2 v b)):=by
  let z:=√w;have Z:0<z:=sqrt_pos.mpr h
  have ZZ:z^2=w:=sq_sqrt h.le
  have X (a:Plane):z*|v.1-a.1|≤w+d2 v a:=by unfold d2;nlinarith only [sq_nonneg (z-|v.1-a.1|),sq_abs (v.1-a.1),sq_nonneg (v.2-a.2),ZZ,h]
  have Y (a:Plane):z*|v.2-a.2|≤w+d2 v a:=by unfold d2;nlinarith only [sq_nonneg (z-|v.2-a.2|),sq_abs (v.2-a.2),sq_nonneg (v.1-a.1),ZZ,h]
  have H:=mul_le_mul (X a) (Y b) (by positivity) (hpos h _ _).le
  have G:=mul_le_mul (Y a) (X b) (by positivity) (hpos h _ _).le
  have K:=abs_add_le ((v.1-a.1)*(v.2-b.2)) ((v.2-a.2)*(v.1-b.1));simp only [abs_mul] at K
  unfold numerator;rw [←ZZ] at H G ⊢;nlinarith only [H,G,mul_le_mul_of_nonneg_left K (sq_nonneg z)]
lemma densityL1 {w:ℝ} (h:0<w) (a b:Plane):Integrable (density a b w):=by
  apply (((wtL1 h a).add (wtL1 h b)).const_mul (32*BF.normC^2/w)).mono'
    (by apply Measurable.aestronglyMeasurable;unfold density numerator d2;fun_prop)
  filter_upwards with v
  let A:=w+d2 v a;let B:=w+d2 v b
  have ha:0<A:=hpos h _ _;have hb:0<B:=hpos h _ _
  have H:w*|numerator a b v|≤2*(A*B):=nbound h a b v
  have c:0≤BF.normC^2:=sq_nonneg _
  change ‖16*BF.normC^2*numerator a b v/(A^3*B^3)‖≤32*BF.normC^2/w*((A^4)⁻¹+(B^4)⁻¹)
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (show 0≤16*BF.normC^2 by positivity),abs_of_pos (by positivity : 0<A^3*B^3)]
  have B1:|numerator a b v|/(A^3*B^3)≤2/w*(A^2*B^2)⁻¹:=by field_simp [ha.ne',hb.ne',h.ne'];nlinarith only [H]
  have B2:(A^2*B^2)⁻¹≤(A^4)⁻¹+(B^4)⁻¹:=by field_simp [ha.ne',hb.ne'];nlinarith [sq_nonneg (A^2-B^2),sq_nonneg (A*B)]
  calc _=(16*BF.normC^2)*(|numerator a b v|/(A^3*B^3)):=by ring
       _≤(16*BF.normC^2)*(2/w*((A^4)⁻¹+(B^4)⁻¹)):=mul_le_mul_of_nonneg_left (B1.trans (mul_le_mul_of_nonneg_left B2 (by positivity))) (by positivity)
       _=_:=by ring
theorem spec_meas (a b:Plane):StronglyMeasurable (spec a b):=by
  have measurableD:Measurable (fun x:ℝ×Plane=>density a b x.1 x.2):=by unfold density numerator d2;fun_prop
  exact measurableD.stronglyMeasurable.integral_prod_right'
theorem spec_cont (a b:Plane) {w:ℝ} (h:0<w):ContinuousAt (spec a b) w:=by
  apply tendsto_integral_filter_of_dominated_convergence (fun v=>‖density a b (w/2) v‖)
  · exact .of_forall fun x=>by apply Measurable.aestronglyMeasurable;unfold density numerator d2;fun_prop
  · filter_upwards [lt_mem_nhds (show w/2<w by linarith)] with x hx;filter_upwards with v
    have A:=hpos (half_pos h) v a;have B:=hpos (half_pos h) v b
    have X:=hpos ((half_pos h).trans hx) v a;have Y:=hpos ((half_pos h).trans hx) v b
    unfold density;simp only [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos (pow_pos X _) (pow_pos Y _)),abs_of_pos (mul_pos (pow_pos A _) (pow_pos B _))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (pow_pos A _) (pow_pos B _)) (by gcongr <;> linarith)
  · exact (densityL1 (half_pos h) a b).norm
  · filter_upwards with v
    change ContinuousAt (fun x=>density a b x v) w
    unfold density
    fun_prop (disch:=first | exact mul_ne_zero (pow_ne_zero _ (hpos h v a).ne') (pow_ne_zero _ (hpos h v b).ne') | positivity)
end AdS5CFT4.Protected.Witten.ShearSlice
#print axioms AdS5CFT4.Protected.Witten.ShearSlice.spec_cont
