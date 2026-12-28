import AdS5CFT4.Protected.EinsteinShearMoments
/-! General off-diagonal second moments. This deliberately proves the
*fixed-depth* radial moment only. At a spin-two twist-saturating
channel the full unprojected joint spacetime absolute integral need
not exist; the projected spatial slice is handled separately. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Second
open Real MeasureTheory EinsteinShear
lemma mixedL1 {M:ℝ}(h:0<M){k:ℕ}(hk:3<(k:ℝ))(i j:I):
 Integrable (fun u:E4=>u i*u j*weight k M u 0):=by
 have Hk:3<k:=by exact_mod_cast hk
 have hk':2<((k-1:ℕ):ℝ):=by
   rw [Nat.cast_sub (by omega:1≤k)]; norm_num;linarith
 apply (weightL1 h (k-1) hk' 0).mono' (by apply Measurable.aestronglyMeasurable;unfold weight;fun_prop)
 filter_upwards with u
 have W:0<‖u‖^2+M:=by positivity
 have K:=mul_le_mul (PiLp.norm_apply_le u i) (PiLp.norm_apply_le u j) (norm_nonneg _) (norm_nonneg _)
 unfold weight
 rw [Real.norm_eq_abs,abs_mul,abs_mul,dist_zero_right,abs_of_nonneg (show 0≤((‖u‖^2+M)^k)⁻¹ by positivity)]
 have Q:|u i| *|u j|≤‖u‖^2+M:=by simp only [Real.norm_eq_abs] at K;nlinarith only [K,h]
 calc _≤(‖u‖^2+M)*((‖u‖^2+M)^k)⁻¹:=mul_le_mul_of_nonneg_right Q (by positivity)
      _=_:=by nth_rw 1 [show k=(k-1)+1 by omega];rw [pow_succ];field_simp [W.ne'] <;>rw [pow_succ] <;>ring
lemma firstL1{M:ℝ}(h:0<M){k:ℕ}(hk:3<(k:ℝ))(i:I):
 Integrable (fun u:E4=>u i*weight k M u 0):=by
 apply ((weightL1 h k (by linarith) 0).add (mixedL1 h hk i i)).mono' (by apply Measurable.aestronglyMeasurable;unfold weight;fun_prop)
 filter_upwards with u
 have Q:|u i|≤1+u i*u i:=by nlinarith [sq_nonneg (|u i|-1),sq_abs (u i)]
 have P:0≤weight k M u 0:=by unfold weight;positivity
 have H:=mul_le_mul_of_nonneg_right Q P
 rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg P]
 simpa only [add_mul,one_mul,Pi.add_apply] using H
private def flip(i:I):E4≃ₗᵢ[ℝ] E4:=LinearIsometryEquiv.piLpCongrRight 2 fun j=>if j=i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
private lemma vanish(i:I)(f:E4→ℝ)(h:∀u,f (flip i u)= -f u):(∫ u,f u)=0:=by
 have H:=(flip i).measurePreserving.integral_comp (flip i).toHomeomorph.measurableEmbedding f
 simp_rw [h] at H;rw [integral_neg] at H;linarith
theorem shifted_moment {M:ℝ}(h:0<M){k:ℕ}(hk:3<(k:ℝ)){i j:I}(ij:i≠j)(A B:ℝ):
 (∫ u:E4,(u i+A)*(u j+B)*weight k M u 0)=A*B*(∫ u,weight k M u 0):=by
 have F (l:I):(∫ u:E4,u l*weight k M u 0)=0:=by
   apply vanish l;intro u
   have D:flip l u l= -u l:=by simp [flip,←PiLp.toLp_apply]
   rw [D];simp [weight,(flip l).norm_map]
 have S:(∫ u:E4,u i*u j*weight k M u 0)=0:=by
   apply vanish i;intro u
   have D:flip i u i= -u i:=by simp [flip,←PiLp.toLp_apply]
   have E:flip i u j=u j:=by simp [flip,ij.symm,←PiLp.toLp_apply]
   rw [D,E];simp [weight,(flip i).norm_map]
 have E (u:E4):(u i+A)*(u j+B)*weight k M u 0=
  ((u i*u j*weight k M u 0+B*(u i*weight k M u 0))+A*(u j*weight k M u 0))+(A*B)*(weight k M u 0):=by ring
 have f:=mixedL1 h hk i j
 have g:=(firstL1 h hk i).const_mul B
 have l:=(firstL1 h hk j).const_mul A
 have fg:Integrable (fun u:E4=>u i*u j*weight k M u 0+B*(u i*weight k M u 0)):=f.add g
 have fgl:Integrable (fun u:E4=>(u i*u j*weight k M u 0+B*(u i*weight k M u 0))+A*(u j*weight k M u 0)):=fg.add l
 simp_rw [E]
 rw [integral_add fgl ((weightL1 h k (by linarith) 0).const_mul (A*B)),integral_add fg l,integral_add f g,integral_const_mul,integral_const_mul,integral_const_mul,F,F,S]
 ring
end AdS5CFT4.Protected.Witten.Contact.Second
#print axioms AdS5CFT4.Protected.Witten.Contact.Second.shifted_moment
