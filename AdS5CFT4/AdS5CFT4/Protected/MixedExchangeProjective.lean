import AdS5CFT4.Protected.MixedExchangeSchwinger
import AdS5CFT4.Protected.MixedExchangeMellinShape

/-! Actual projective reduction of the mixed scalar exchange. The
single scale is integrated with the genuine Gamma(p+1) measure;
this yields the proper unequal-weight D_{2,1,p,p−1}. A positive
diagonal Jacobian in the three actual shape coordinates calibrates
it to the same cross-ratios (U,V) as the original external (2,2,p,p)
diagram. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact Four Mellin

def projectiveM(p:ℝ)(a b c e:E4)(u:Shape):ℝ:=u.2.1^(p-1)*u.2.2^(p-2)*(projectiveQ a b c e u)^(-(p+1))
lemma scaleM_point(p:ℝ)(a b c e:E4){r:ℝ}(hr:0<r){u:Shape}(hu:u∈cone):
 Four.pull (schM p a b c e) r u= u.2.1^(p-1)*u.2.2^(p-2)*(T (coords 1 u))^(-(p+1))*
 Four.aux (p+1) (projectiveQ a b c e u/T (coords 1 u)) r:=by
 let TT:=T (coords 1 u);let QQ:=projectiveQ a b c e u
 have ht:0<TT:=T_pos ⟨zero_lt_one,hu.1,hu.2.1,hu.2.2⟩
 have hT:T (coords r (r • u))=r*TT:=by unfold TT T coords;change r+r*u.1+r*u.2.1+r*u.2.2=r*(1+u.1+u.2.1+u.2.2);ring
 have hQ:pairsQ (coords r (r • u)) a b c e=r^2*QQ:=by unfold QQ projectiveQ pairsQ coords;dsimp;ring
 have hL:lengthsM p (coords r (r • u))=r^(2*p-2)*(u.2.1^(p-1)*u.2.2^(p-2)):=by
   unfold lengthsM coords
   change r*(r*u.2.1)^(p-1)*(r*u.2.2)^(p-2)=_
   rw [mul_rpow hr.le hu.2.1.le,mul_rpow hr.le hu.2.2.le]
   have R:r*r^(p-1)*r^(p-2)=r^(2*p-2):=by
    calc r*r^(p-1)*r^(p-2)=r^(1:ℝ)*r^(p-1)*r^(p-2):=by rw [rpow_one]
         _=_:=by rw [←rpow_add hr,←rpow_add hr];congr 1;ring
   rw [←R];ring
 have hPow:r^3*r^(2*p-2)*r^(-(p+1))=r^(p+1-1):=by
  rw [←rpow_natCast,←rpow_add hr,←rpow_add hr];congr 1;norm_num;ring
 have he: -(r^2*QQ/(r*TT))= -((QQ/TT)*r):=by field_simp [hr.ne',ht.ne'] <;>ring
 rw [Four.pull,schM,hL,hT,hQ,he,mul_rpow hr.le ht.le,Four.aux,←hPow];ring
lemma actual_integrated_scale{p:ℝ}(hp:1<p){a b c e:E4}(h:separated a b c e){u:Shape}(hu:u∈cone):
 (∫r,Four.pull (schM p a b c e) r u ∂rayMeasure)=Gamma (p+1)*projectiveM p a b c e u:=by
 have T0:0<T (coords 1 u):=T_pos ⟨zero_lt_one,hu.1,hu.2.1,hu.2.2⟩
 have Q0:=projectiveQ_pos h hu
 rw [integral_congr_ae ((ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).mono (fun _ hr=>scaleM_point p a b c e hr hu)),
   integral_const_mul,aux_int (by linarith) (div_pos Q0 T0),div_rpow Q0.le T0.le,projectiveM]
 field_simp [show (T (coords 1 u))^(-(p+1))≠0 by positivity] <;>ring

theorem actual_projective_four{p:ℝ}(hp:1<p){a b c e:E4}(h:separated a b c e):
 (∫P,shiftedDensity p a b c e P ∂halfSpace 4)=π^2*p/2*∫u,projectiveM p a b c e u ∂triples:=by
 rw [actual_shifted_schwinger hp h,projective_swap (by unfold schM lengthsM T pairsQ;fun_prop) (shifted_schwinger_L1 hp h),
    integral_congr_ae (cone_ae.mono (fun _ hu=>actual_integrated_scale hp h hu)),integral_const_mul,Gamma_add_one (by linarith: p≠0)]
 field_simp [(Gamma_pos_of_pos (show 0<p by linarith)).ne'] <;>ring

def sixMixed{a b c e:E4}(h:separated a b c e):Six:=
 ⟨dist a b^2,dist a c^2,dist a e^2,dist b c^2,dist b e^2,dist c e^2,
 sq_pos_of_pos (dist_pos.mpr h.1),sq_pos_of_pos (dist_pos.mpr h.2.1),sq_pos_of_pos (dist_pos.mpr h.2.2.1),
 sq_pos_of_pos (dist_pos.mpr h.2.2.2.1),sq_pos_of_pos (dist_pos.mpr h.2.2.2.2.1),sq_pos_of_pos (dist_pos.mpr h.2.2.2.2.2)⟩

lemma actual_raw_shape(p:ℝ)(a b c e:E4)(h:separated a b c e)(u:Shape):
 projectiveM p a b c e u=u.2.1^(p-1)*u.2.2^(p-2)*(Six.rawQ (sixMixed h) u)^(-(p+1)):=by
 unfold projectiveM projectiveQ Six.rawQ sixMixed pairsQ coords;dsimp;ring_nf

def scaleMixed(p:ℝ)(s:Six):ℝ:=s.sy*s.sz*s.sx*s.sz^(p-1)*s.sx^(p-2)*s.F^(-(p+1))
lemma shifted_diag(p:ℝ){a b c e:E4}(h:separated a b c e){u:Shape}(hu:u∈cone):
 let s:=sixMixed h
 s.sy*s.sz*s.sx*projectiveM p a b c e (s.sy*u.1,(s.sz*u.2.1,s.sx*u.2.2))=
 scaleMixed p s*shapeMixed p s.crossU s.crossV u:=by
 dsimp only
 let s:=sixMixed h
 have syP:0<s.sy:=div_pos s.h2 s.h4
 have szP:0<s.sz:=div_pos s.h1 s.h4
 have sxP:0<s.sx:=div_pos s.h2 s.h6
 have FP:0<s.F:=div_pos (mul_pos s.h1 s.h2) s.h4
 have Up:0<s.crossU:=div_pos (mul_pos s.h2 s.h5) (mul_pos s.h1 s.h6)
 have Vp:0<s.crossV:=div_pos (mul_pos s.h3 s.h4) (mul_pos s.h1 s.h6)
 have X:0<u.2.2:=hu.2.2
 have Y:0<u.1:=hu.1
 have Z:0<u.2.1:=hu.2.1
 have QP:0<Mellin.Q s.crossU s.crossV u.2.2 u.1 u.2.1:=by unfold Mellin.Q;positivity
 change s.sy*s.sz*s.sx*projectiveM p a b c e (s.sy*u.1,(s.sz*u.2.1,s.sx*u.2.2))=_
 rw [actual_raw_shape p a b c e h]
 change s.sy*s.sz*s.sx*((s.sz*u.2.1)^(p-1)*(s.sx*u.2.2)^(p-2)*(s.rawQ (s.sy*u.1,(s.sz*u.2.1,s.sx*u.2.2)))^(-(p+1)))=_
 rw [s.qcal,mul_rpow szP.le hu.2.1.le,mul_rpow sxP.le hu.2.2.le,mul_rpow FP.le QP.le]
 unfold scaleMixed shapeMixed;ring

lemma actual_distance_prefactor(p:ℝ)(s:Six):scaleMixed p s/s.be=(s.ab^(-(2:ℝ))*s.ce^(-p))/s.crossU:=by
 have Sy:0<s.sy:=div_pos s.h2 s.h4
 have Sz:0<s.sz:=div_pos s.h1 s.h4
 have Sx:0<s.sx:=div_pos s.h2 s.h6
 have F:0<s.F:=div_pos (mul_pos s.h1 s.h2) s.h4
 have U:0<s.crossU:=div_pos (mul_pos s.h2 s.h5) (mul_pos s.h1 s.h6)
 have XR:s.crossU/s.be=s.sy*s.sx/s.F:=by unfold Six.crossU Six.sy Six.sx Six.F;field_simp [s.h1.ne',s.h2.ne',s.h4.ne',s.h5.ne',s.h6.ne'] <;>ring
 have R1:s.sy/s.F=s.ab⁻¹:=by unfold Six.sy Six.F;field_simp [s.h1.ne',s.h2.ne',s.h4.ne']
 have R2:s.sz*s.sx/s.F=s.ce⁻¹:=by unfold Six.sz Six.sx Six.F;field_simp [s.h1.ne',s.h2.ne',s.h4.ne',s.h6.ne']
 have V1:s.sz^(p-1)*s.sz=s.sz^p:=by rw [←rpow_add_one Sz.ne',sub_add_cancel]
 have V2:s.sx^(p-2)*s.sx^2=s.sx^p:=by rw [←rpow_two,←rpow_add Sx];congr 1;ring
 have V3:s.F^(-(p+1))*s.F⁻¹=s.F^(-p)*s.F^(-(2:ℝ)):=by
  rw [←rpow_neg_one,←rpow_add F,←rpow_add F];congr 1;ring
 apply (mul_left_cancel₀ U.ne')
 calc s.crossU*(scaleMixed p s/s.be)=(s.crossU/s.be)*scaleMixed p s:=by ring
  _=(s.sy/s.F)^2*(s.sz*s.sx/s.F)^p:=by
   have V3':s.F^(-(p+1))*s.F⁻¹=(s.F^p)⁻¹*(s.F^2)⁻¹:=by rw [V3,rpow_neg F.le p,rpow_neg F.le (2:ℝ),rpow_two]
   rw [XR];unfold scaleMixed
   rw [div_rpow (by positivity) F.le,mul_rpow Sz.le Sx.le,div_pow,div_eq_mul_inv,div_eq_mul_inv,←V1,←V2]
   calc _=s.sy^2*s.sz^(p-1)*s.sz*s.sx^(p-2)*s.sx^2*(s.F^(-(p+1))*s.F⁻¹):=by ring
        _=_:=by rw [V3'];ring
  _=_:=by
   rw [R1,R2,inv_pow,inv_rpow s.h6.le,←rpow_neg s.h6.le]
   rw [show (s.ab^2)⁻¹=s.ab^(-(2:ℝ)) by rw [rpow_neg s.h1.le,rpow_two]]
   field_simp [U.ne']

theorem actual_projective_profile(m:ℕ){a b c e:E4}(h:separated a b c e):
 let s:=sixMixed h
 diagram m a b c e=π^2*(charge m:ℝ)/(8*((charge m:ℝ)-1))*
   (s.ab^(-(2:ℝ))*s.ce^(-(charge m:ℝ)))*mixedProfile (charge m:ℝ) s.crossU s.crossV:=by
 dsimp only
 let s:=sixMixed h
 have syP:0<s.sy:=div_pos s.h2 s.h4
 have szP:0<s.sz:=div_pos s.h1 s.h4
 have sxP:0<s.sx:=div_pos s.h2 s.h6
 have U:0<s.crossU:=div_pos (mul_pos s.h2 s.h5) (mul_pos s.h1 s.h6)
 have C:(dist b e^2)=s.be:=rfl
 rw [(actual_two_vertex m h).2,actual_projective_four (charge_gt m) h,diagonal_integral syP szP sxP,
   integral_congr_ae (cone_ae.mono (fun u hu=>shifted_diag (charge m:ℝ) h hu)),integral_const_mul,C]
 change _=π^2*(charge m:ℝ)/(8*((charge m:ℝ)-1))*(s.ab^(-(2:ℝ))*s.ce^(-(charge m:ℝ)))*mixedProfile _ _ _
 unfold mixedProfile
 have R:=actual_distance_prefactor (charge m:ℝ) s
 calc _=π^2*(charge m:ℝ)/(8*((charge m:ℝ)-1))*(scaleMixed (charge m:ℝ) s/s.be)*∫u,shapeMixed (charge m:ℝ) s.crossU s.crossV u ∂triples:=by
       field_simp [s.h5.ne',sub_ne_zero.mpr (charge_gt m).ne'] <;>ring
      _=_:=by rw [R];ring
#print axioms actual_projective_four
#print axioms actual_projective_profile
end AdS5CFT4.Protected.Witten.MixedExchange
