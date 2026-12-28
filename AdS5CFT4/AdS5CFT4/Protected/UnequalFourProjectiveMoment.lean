import AdS5CFT4.Protected.UnequalFourDerivativeWard

/-! A genuine positive projective Beta moment, used for position
space D-function recurrences. It integrates a marked edge rather
than relying on uniqueness of a real Mellin transform. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open Real MeasureTheory Set Filter Mellin

lemma scaled_beta_moment{A B b D:ℝ}(hA:0<A)(hB:0<B)(hb:0<b)(hD:b<D):
 (∫t,t^(b-1)*(A+B*t)^(-D) ∂rayMeasure)=
   A^(-(D-b))*B^(-b)*beta b (D-b):=by
 have H:=feynman hA hB (sub_pos.mpr hD) hb
 unfold mixedDen at H
 simpa only [show D-b+b=D by ring,mul_comm B] using H

lemma beta_step{b d:ℝ}(hb:0<b)(hd:0<d):beta (b+1) d=b/(b+d)*beta b d:=by
 unfold beta
 rw [Gamma_add_one hb.ne',show b+1+d=b+d+1 by ring,Gamma_add_one (add_pos hb hd).ne']
 field_simp [(add_pos hb hd).ne',(Gamma_pos_of_pos (add_pos hb hd)).ne']
 <;>ring

/-- First moment of the actual normalized affine denominator:
no surface term at either endpoint, b>0 and D>b. -/
theorem actual_affine_moment{A B b D:ℝ}(hA:0<A)(hB:0<B)(hb:0<b)(hD:b<D)(C:ℝ):
 (∫t,C*(t^(b-1)*(A+B*t)^(-D))*(B*t/(A+B*t)) ∂rayMeasure)=
 b/D*(∫t,C*(t^(b-1)*(A+B*t)^(-D)) ∂rayMeasure):=by
 have hPos:0<D:=lt_trans hb hD
 have E:∀ᵐ t:ℝ ∂rayMeasure,
   C*(t^(b-1)*(A+B*t)^(-D))*(B*t/(A+B*t))=
   (C*B)*(t^((b+1)-1)*(A+B*t)^(-(D+1))):=by
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  have hQ:0<A+B*t:=by exact add_pos hA (mul_pos hB ht)
  have J:t^(b-1)*t=t^((b+1)-1):=by rw [←rpow_add_one ht.ne'];congr 1;ring
  have K:(A+B*t)^(-D)/(A+B*t)=(A+B*t)^(-(D+1)):=by
   rw [div_eq_mul_inv,←rpow_neg_one (A+B*t),←rpow_add hQ];congr 1;ring
  rw [←J,←K];ring
 rw [integral_congr_ae E,integral_const_mul,integral_const_mul,
   scaled_beta_moment hA hB (by linarith : 0<b+1) (by linarith : b+1<D+1),
   scaled_beta_moment hA hB hb hD]
 rw [show D+1-(b+1)=D-b by ring,beta_step hb (sub_pos.mpr hD),show b+(D-b)=D by ring]
 have H:B^(-(b+1))*B=B^(-b):=by rw [←rpow_add_one hB.ne'];congr 1;ring
 rw [←H];ring

def edgeMonomial(U V:ℝ)(u:Shape):Edge→ℝ
 | .ab=>u.1 | .ac=>u.2.1 | .ae=>V*u.2.2
 | .bc=>u.1*u.2.1 | .be=>U*u.1*u.2.2 | .ce=>u.2.1*u.2.2
def totalQ(U V:ℝ)(u:Shape):ℝ:=Mellin.Q U V u.2.2 u.1 u.2.1

lemma Qpositive{U V:ℝ}(hU:0<U)(hV:0<V){u:Shape}(hu:u∈cone):0<totalQ U V u:=by
 unfold totalQ Mellin.Q
 obtain ⟨hy,hz,hx⟩:=hu
 change 0<u.1 at hy
 change 0<u.2.1 at hz
 change 0<u.2.2 at hx
 positivity
lemma actual_mark_shape(w:Weights)(i:Edge){U V:ℝ}(hU:0<U)(hV:0<V){u:Shape}(hu:u∈cone):
 bias i U V*shape (raised w i) U V u=shape w U V u*(edgeMonomial U V u i/totalQ U V u):=by
 have hQ:=Qpositive hU hV hu
 have hy:0<u.1:=hu.1
 have hz:0<u.2.1:=hu.2.1
 have hx:0<u.2.2:=hu.2.2
 have E:(totalQ U V u)^(-(w.D+1))=(totalQ U V u)^(-w.D)/(totalQ U V u):=by
  rw [div_eq_mul_inv,←rpow_neg_one (totalQ U V u),←rpow_add hQ];congr 1;ring
 unfold shape
 rw [raised_D]
 change bias i U V*(u.1^(w.b+i.incB-1)*u.2.1^(w.c+i.incC-1)*u.2.2^(w.e+i.incE-1)*(totalQ U V u)^(-(w.D+1)))=_
 rw [show w.b+i.incB-1=(w.b-1)+i.incB by ring,show w.c+i.incC-1=(w.c-1)+i.incC by ring,
  show w.e+i.incE-1=(w.e-1)+i.incE by ring,rpow_add hy,rpow_add hz,rpow_add hx,E]
 cases i <;>simp [bias,edgeMonomial,Edge.mark,Edge.incB,Edge.incC,Edge.incE,totalQ] <;>ring

lemma profile_actual_L1(w:Weights){a b c e:E4}(h:separated a b c e)
 (hL:Integrable (density w a b c e) (halfSpace 4)):
 Integrable (shape w (orderedSix h).crossU (orderedSix h).crossV) triples:=by
 apply Integrable.of_integral_ne_zero
 intro H
 have E:=actual_unequal_profile w h hL
 change Dfun w a b c e=amplitudeScale w*externalScale w (orderedSix h)*profile w (orderedSix h).crossU (orderedSix h).crossV at E
 unfold profile at E
 rw [H,mul_zero] at E
 exact (Dfun_pos w a b c e hL).ne' E

#print axioms actual_affine_moment
#print axioms actual_mark_shape
#print axioms profile_actual_L1
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal
