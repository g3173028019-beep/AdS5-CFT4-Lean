import AdS5CFT4.Protected.ContactFrame
import AdS5CFT4.Protected.MaxwellSourceMass
/-! # Off-diagonal shear insertion on a shifted four-dimensional radial kernel
Two actual derivative scalar legs supply an off-diagonal quadratic numerator.
A genuine volume-preserving axis reflection removes all centered mixed and
first moments. What survives is the product of the two distinct displacements. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.EinsteinShear
open Real Set MeasureTheory Contact
abbrev I:=Fin 4
def weight (k:ℕ) (M:ℝ) (u a:E4):ℝ:=((dist u a^2+M)^k)⁻¹
lemma weight_mass {M:ℝ} (h:0<M) (k:ℕ) (hk:2<(k:ℝ)) (a:E4):
    (∫ u,weight k M u a)=M^(2-(k:ℝ))*(π^2/(((k:ℝ)-1)*((k:ℝ)-2))):=by
  have Q:=centered (d:=(k:ℝ)) h a;rw [mass_four hk] at Q
  simpa only [weight,rpow_neg_eq_inv_rpow,rpow_natCast,inv_pow,Nat.cast_ofNat,show (4:ℝ)/2=2 by norm_num] using Q
lemma weightL1 {M:ℝ} (h:0<M) (k:ℕ) (hk:2<(k:ℝ)) (a:E4): Integrable (fun u=>weight k M u a):=by
  apply Integrable.of_integral_ne_zero;rw [weight_mass h k hk]
  exact (mul_pos (rpow_pos_of_pos h _) (div_pos (sq_pos_of_pos pi_pos) (mul_pos (by linarith) (by linarith)))).ne'
lemma mixedL1 {M:ℝ} (h:0<M) (i j:I): Integrable (fun u:E4=>u i*u j*weight 6 M u 0):=by
  apply (weightL1 h 5 (by norm_num) 0).mono' (by apply Measurable.aestronglyMeasurable; unfold weight;fun_prop)
  filter_upwards with u
  have W:0<‖u‖^2+M:=by positivity
  have K:=mul_le_mul (PiLp.norm_apply_le u i) (PiLp.norm_apply_le u j) (norm_nonneg _) (norm_nonneg _)
  unfold weight;rw [Real.norm_eq_abs,abs_mul,abs_mul,dist_zero_right,abs_of_nonneg (show 0≤((‖u‖^2+M)^6)⁻¹ by positivity)]
  have Q:|u i| * |u j|≤‖u‖^2+M:=by simp only [Real.norm_eq_abs] at K; nlinarith only [K,h]
  calc _≤(‖u‖^2+M)*((‖u‖^2+M)^6)⁻¹:=mul_le_mul_of_nonneg_right Q (by positivity)
       _=_:=by field_simp [W.ne']
lemma firstL1 {M:ℝ} (h:0<M) (i:I): Integrable (fun u:E4=>u i*weight 6 M u 0):=by
  apply ((weightL1 h 6 (by norm_num) 0).add (mixedL1 h i i)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold weight;fun_prop)
  filter_upwards with u
  have Q:|u i|≤1+u i*u i:=by nlinarith [sq_nonneg (|u i|-1),sq_abs (u i)]
  have H:=mul_le_mul_of_nonneg_right Q (show 0≤weight 6 M u 0 by unfold weight;positivity)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤weight 6 M u 0 by unfold weight;positivity)];simpa only [add_mul,one_mul,Pi.add_apply] using H

private def reflect (i:I):E4≃ₗᵢ[ℝ] E4:=LinearIsometryEquiv.piLpCongrRight 2 fun j=>if j=i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
private lemma vanish (i:I) (f:E4→ℝ) (h:∀ u,f (reflect i u)= -f u):(∫ u,f u)=0:=by
  have H:=(reflect i).measurePreserving.integral_comp (reflect i).toHomeomorph.measurableEmbedding f
  simp_rw [h] at H;rw [integral_neg] at H;linarith
theorem shifted_moment {M:ℝ} (h:0<M) {i j:I} (ij:i≠j) (A B:ℝ):
    (∫ u:E4,(u i+A)*(u j+B)*weight 6 M u 0)=A*B*(π^2/(20*M^4)):=by
  have F (k:I):(∫ u:E4,u k*weight 6 M u 0)=0:=by
    apply vanish k;intro u
    have D:reflect k u k= -u k:=by simp [reflect,←PiLp.toLp_apply]
    rw [D];simp [weight,(reflect k).norm_map]
  have S:(∫ u:E4,u i*u j*weight 6 M u 0)=0:=by
    apply vanish i;intro u
    have D:reflect i u i= -u i:=by simp [reflect,←PiLp.toLp_apply]
    have E:reflect i u j=u j:=by simp [reflect,ij.symm,←PiLp.toLp_apply]
    rw [D,E];simp [weight,(reflect i).norm_map]
  have E (u:E4):(u i+A)*(u j+B)*weight 6 M u 0=
    ((u i*u j*weight 6 M u 0+B*(u i*weight 6 M u 0))+A*(u j*weight 6 M u 0))+(A*B)*(weight 6 M u 0):=by ring
  have f:=mixedL1 h i j;have g:=(firstL1 h i).const_mul B;have l:=(firstL1 h j).const_mul A
  have fg:Integrable (fun u:E4=>u i*u j*weight 6 M u 0+B*(u i*weight 6 M u 0)):=f.add g
  have fgl:Integrable (fun u:E4=>(u i*u j*weight 6 M u 0+B*(u i*weight 6 M u 0))+A*(u j*weight 6 M u 0)):=fg.add l
  simp_rw [E];rw [integral_add fgl ((weightL1 h 6 (by norm_num) 0).const_mul (A*B)),integral_add fg l,integral_add f g,integral_const_mul,integral_const_mul,integral_const_mul,F,F,S,weight_mass h 6 (by norm_num)]
  norm_num [rpow_neg_eq_inv_rpow] <;> first | trivial | (ring_nf;simp)
end AdS5CFT4.Protected.Witten.EinsteinShear
#print axioms AdS5CFT4.Protected.Witten.EinsteinShear.shifted_moment
