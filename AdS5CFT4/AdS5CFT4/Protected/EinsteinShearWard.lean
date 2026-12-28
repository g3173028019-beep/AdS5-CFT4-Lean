import AdS5CFT4.Protected.EinsteinShearProjection
/-! # Absolute radial moments and the constant boundary-metric Ward identity
The zero-transfer Tᵢⱼ insertion actually integrated in AdS equals the
derivative of the separately computed BF two-point function under gᵢⱼ=gⱼᵢ=h.
No stress-tensor OPE coefficient is fitted as an input. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.EinsteinShear
open Real Set Filter MeasureTheory Contact
lemma shape_pos {p z t:ℝ} (hp:0<p) (hz:0<z) (ht:0<t):0<shape p z t:=by unfold shape;positivity
private lemma P0 {M:ℝ} (hm:0<M):
    (∫ z in Ioi (0:ℝ),z/(z^2+M)^4)=1/(6*M^3):=by
  have H:=radial_power (u:=1) (v:=3) (by norm_num) (by norm_num) hm
  norm_num [beta,rpow_neg_eq_inv_rpow,Gamma_nat_eq_factorial] at H
  simp_rw [add_comm M] at H
  simp only [div_eq_mul_inv];rw [H];ring
private lemma P2 {M:ℝ} (hm:0<M):
    (∫ z in Ioi (0:ℝ),z^3/(z^2+M)^4)=1/(12*M^2):=by
  have H:=radial_power (u:=2) (v:=2) (by norm_num) (by norm_num) hm
  norm_num [beta,rpow_neg_eq_inv_rpow,Gamma_nat_eq_factorial] at H
  simp_rw [add_comm M] at H
  simp only [div_eq_mul_inv];rw [H];ring
lemma Z0 {p t:ℝ} (hp:0<p) (ht:0<t):(∫ z,shape p z t ∂rayMeasure)=
    (1/(6*p^3))*ray 1 1 t:=by
  have C:0<1+t:=by positivity
  have M:0<t*p/(1+t)^2:=by positivity
  have E (z:ℝ):shape p z t=t^3/(1+t)^8*(z/(z^2+t*p/(1+t)^2)^4):=by unfold shape;ring
  simp_rw [E];rw [integral_const_mul,P0 M];norm_num [ray,rpow_neg_eq_inv_rpow]
  field_simp [hp.ne',ht.ne',C.ne'] <;> ring
lemma Z2 {p t:ℝ} (hp:0<p) (ht:0<t):(∫ z:ℝ,z^2*shape p z t ∂rayMeasure)=
    (1/(12*p^2))*ray 2 2 t:=by
  have C:0<1+t:=by positivity
  have M:0<t*p/(1+t)^2:=by positivity
  have E (z:ℝ):z^2*shape p z t=t^3/(1+t)^8*(z^3/(z^2+t*p/(1+t)^2)^4):=by unfold shape;ring
  simp_rw [E];rw [integral_const_mul,P2 M];norm_num [ray,rpow_neg_eq_inv_rpow]
  field_simp [hp.ne',ht.ne',C.ne'] <;> ring

private lemma Fub (p A k:ℝ) (hA:0<A) (hk:0<k) (f:ℝ→ℝ→ℝ)
    (hm:Measurable (Function.uncurry f)) (positive:∀ {t z},0<t→0<z→0<f t z)
    (read:∀ {t:ℝ},0<t→(∫ z,f t z ∂rayMeasure)=A*ray k k t):
    (∫ z,(∫ t,f t z ∂rayMeasure) ∂rayMeasure)=A*beta k k:=by
  have ar:∀ᵐ t:ℝ ∂rayMeasure,0<t:=ae_restrict_mem measurableSet_Ioi
  have sec:=ar.mono (fun t ht=>read ht)
  have J:Integrable (Function.uncurry f) (rayMeasure.prod rayMeasure):=by
    apply positive_fubini f hm
    · filter_upwards [ar] with t ht;filter_upwards [ar] with z hz using (positive ht hz).le
    · filter_upwards [ar,sec] with t ht hs;rw [hs];exact mul_pos hA (ray_pos ht _ _)
    · rw [integral_congr_ae sec,integral_const_mul,beta_ray hk hk];exact mul_pos hA (beta_pos hk hk)
  rw [←integral_integral_swap J,integral_congr_ae sec,integral_const_mul,beta_ray hk hk]

theorem raw_moments {p:ℝ} (hp:0<p):
    (∫ z,shapeZ p z ∂rayMeasure)=1/(6*p^3) ∧
    (∫ z:ℝ,z^2*shapeZ p z ∂rayMeasure)=1/(72*p^2):=by
  have A:=Fub p (1/(6*p^3)) 1 (by positivity) (by norm_num) (fun t z=>shape p z t)
    (by unfold Function.uncurry shape;fun_prop) (fun ht hz=>shape_pos hp hz ht) (fun ht=>Z0 hp ht)
  have B:=Fub p (1/(12*p^2)) 2 (by positivity) (by norm_num) (fun t z=>z^2*shape p z t)
    (by unfold Function.uncurry shape;fun_prop) (fun ht hz=>mul_pos (sq_pos_of_pos hz) (shape_pos hp hz ht)) (fun ht=>Z2 hp ht)
  simp_rw [integral_const_mul] at B
  norm_num [beta,Gamma_nat_eq_factorial] at A B
  exact ⟨by unfold shapeZ;rw [A];ring,by dsimp only [shapeZ];rw [B];ring⟩

def sheared2 (i j:I) (a b:E4) (h:ℝ):=BF.normC/(dist a b^2+2*h*(a i-b i)*(a j-b j))^2
/-- g_ij=g_ji=h changes the conformal separation by 2h dᵢdⱼ. -/
theorem metric_ward {i j:I} (ij:i≠j) {a b:E4} (ab:a≠b):
    HasDerivAt (sheared2 i j a b) (∫ z,source i j a b z ∂rayMeasure) 0:=by
  have D:0<dist a b:=dist_pos.mpr ab
  have ar:∀ᵐ z:ℝ ∂rayMeasure,0<z:=ae_restrict_mem measurableSet_Ioi
  have S:=ar.mono (fun z hz=>true_source hz ij a b)
  rw [integral_congr_ae S,integral_const_mul,(raw_moments (sq_pos_of_pos D)).1]
  have K:=((hasDerivAt_const (0:ℝ) BF.normC).div (((((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (a i-b i)).mul_const (a j-b j)).const_add (dist a b^2) |>.pow 2)
    (by simp [D.ne']))
  unfold sheared2;convert K using 1 <;> first | rfl | (dsimp;unfold BF.normC;field_simp [pi_ne_zero,D.ne'] <;> ring)
end AdS5CFT4.Protected.Witten.EinsteinShear
#print axioms AdS5CFT4.Protected.Witten.EinsteinShear.metric_ward
