import AdS5CFT4.Protected.UnequalFourProjectiveMoment

/-! Position-space row recurrence of the actual positive D integrals.
The normalizing Gamma factors are kept; equality is established
directly on the positive projective cone, not inferred from a real
Mellin transform or a nonexistent common channel strip. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open Real MeasureTheory Set Filter Mellin

def markedShape(w:Weights)(i:Edge)(U V:ℝ)(u:Shape):ℝ:=bias i U V*shape (raised w i) U V u
def bRowShape(w:Weights)(U V:ℝ)(u:Shape):ℝ:=
 markedShape w .ab U V u+markedShape w .bc U V u+markedShape w .be U V u

lemma bRowPoint(w:Weights){U V:ℝ}(hU:0<U)(hV:0<V){u:Shape}(hu:u∈cone):
 bRowShape w U V u=shape w U V u*((1+u.2.1+U*u.2.2)*u.1/totalQ U V u):=by
 unfold bRowShape markedShape
 rw [actual_mark_shape w .ab hU hV hu,actual_mark_shape w .bc hU hV hu,
     actual_mark_shape w .be hU hV hu]
 unfold edgeMonomial
 ring

lemma actual_b_slice(w:Weights){U V:ℝ}(hU:0<U)(hV:0<V)(hb:w.b<w.D)
 {p:Pair}(hz:0<p.1)(hx:0<p.2):
 (∫y,bRowShape w U V (y,p) ∂rayMeasure)=
 (w.b/w.D)*(∫y,shape w U V (y,p) ∂rayMeasure):=by
 let A:=V*p.2+p.2*p.1+p.1
 let B:=1+p.1+U*p.2
 let C:=p.1^(w.c-1)*p.2^(w.e-1)
 have hA:0<A:=by dsimp [A];positivity
 have hB:0<B:=by dsimp [B];positivity
 have Q(y:ℝ):totalQ U V (y,p)=A+B*y:=by unfold totalQ Mellin.Q A B;ring
 have E(y:ℝ):shape w U V (y,p)=C*(y^(w.b-1)*(A+B*y)^(-w.D)):=by
  unfold shape
  change y^(w.b-1)*p.1^(w.c-1)*p.2^(w.e-1)*(totalQ U V (y,p))^(-w.D)=_
  rw [Q];unfold C;ring
 have R:∀ᵐ y:ℝ ∂rayMeasure,bRowShape w U V (y,p)=C*(y^(w.b-1)*(A+B*y)^(-w.D))*(B*y/(A+B*y)):=by
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
  rw [bRowPoint w hU hV (show (y,p)∈cone from ⟨hy,hz,hx⟩),E,Q]
 rw [integral_congr_ae R]
 simp_rw [E]
 exact actual_affine_moment hA hB w.hb hb C

lemma markedShape_actual_L1(w:Weights)(i:Edge){a b c e:E4}(h:separated a b c e)
 (hL:Integrable (density w a b c e) (halfSpace 4)):
 Integrable (markedShape w i (orderedSix h).crossU (orderedSix h).crossV) triples:=by
 exact (profile_actual_L1 _ h (actual_raised_L1 w i h hL)).const_mul _

theorem actual_b_row(w:Weights){a b c e:E4}(h:separated a b c e)
 (hL:Integrable (density w a b c e) (halfSpace 4))(hb:w.b<w.D):
 let s:=orderedSix h
 markedProfile w .ab s.crossU s.crossV+markedProfile w .bc s.crossU s.crossV+
 markedProfile w .be s.crossU s.crossV=(w.b/w.D)*profile w s.crossU s.crossV:=by
 dsimp only
 let s:=orderedSix h
 have hU:0<s.crossU:=div_pos (mul_pos s.h2 s.h5) (mul_pos s.h1 s.h6)
 have hV:0<s.crossV:=div_pos (mul_pos s.h3 s.h4) (mul_pos s.h1 s.h6)
 have H:=profile_actual_L1 w h hL
 have A:=markedShape_actual_L1 w .ab h hL
 have B:=markedShape_actual_L1 w .bc h hL
 have C:=markedShape_actual_L1 w .be h hL
 have J:Integrable (bRowShape w s.crossU s.crossV) triples:=(A.add B).add C
 have E:∀ᵐ p:Pair ∂pairs,(∫y,bRowShape w s.crossU s.crossV (y,p) ∂rayMeasure)=
   (w.b/w.D)*(∫y,shape w s.crossU s.crossV (y,p) ∂rayMeasure):=
   uvPositive.mono (fun _ hp=>actual_b_slice w hU hV hb hp.1 hp.2)
 have M:(∫u,bRowShape w s.crossU s.crossV u ∂triples)=(w.b/w.D)*profile w s.crossU s.crossV:=by
  unfold profile
  rw [integral_prod_symm _ J,integral_prod_symm _ H,integral_congr_ae E,integral_const_mul]
 have T:=integral_add (A.add B) C
 have U:=integral_add A B
 simp only [Pi.add_apply] at T U
 unfold bRowShape at M
 rw [T,U] at M
 simpa only [markedShape,markedProfile,profile,integral_const_mul] using M

lemma actual_raised_scale(w:Weights)(i:Edge):
 edgeWeight w i*amplitudeScale (raised w i)=w.D*(w.D-2)*amplitudeScale w:=by
 have E:=actual_derivative_coeff w i
 have J(w:Weights):amplitudeScale w=mellinConstant w*Gamma w.D:=by unfold amplitudeScale mellinConstant;ring
 rw [J,J,raised_D,Gamma_add_one (show w.D≠0 by linarith [w.hD])]
 linear_combination (w.D*Gamma w.D)*E

lemma b_profile_recurrence(w:Weights){a b c e:E4}(h:separated a b c e)
 (hL:Integrable (density w a b c e) (halfSpace 4))(hb:w.b<w.D):
 let s:=orderedSix h
 derivativeProfile w .ab s.crossU s.crossV+derivativeProfile w .bc s.crossU s.crossV+
 derivativeProfile w .be s.crossU s.crossV=
 -w.b*(w.b-4)*amplitudeScale w*profile w s.crossU s.crossV:=by
 dsimp only
 let s:=orderedSix h
 have J:=actual_b_row w h hL hb
 unfold derivativeProfile
 have E(i:Edge):edgeWeight w i*(amplitudeScale w*profile w s.crossU s.crossV-
  2*amplitudeScale (raised w i)*markedProfile w i s.crossU s.crossV)=
  edgeWeight w i*amplitudeScale w*profile w s.crossU s.crossV-
  2*w.D*(w.D-2)*amplitudeScale w*markedProfile w i s.crossU s.crossV:=by
  linear_combination (-2*markedProfile w i s.crossU s.crossV)*actual_raised_scale w i
 rw [E,E,E]
 have B:edgeWeight w .ab+edgeWeight w .bc+edgeWeight w .be=w.b*(2*w.D-w.b):=by unfold edgeWeight pairWeights Weights.D;dsimp;ring
 have HD:w.D≠0:=by linarith [w.hD]
 have T:w.D*(markedProfile w .ab s.crossU s.crossV+markedProfile w .bc s.crossU s.crossV+markedProfile w .be s.crossU s.crossV)=w.b*profile w s.crossU s.crossV:=by rw [J];field_simp <;>rfl
 linear_combination amplitudeScale w*profile w s.crossU s.crossV*B-2*(w.D-2)*amplitudeScale w*T

theorem actual_position_row_b(w:Weights){a b c e:E4}(h:separated a b c e)
 (hL:Integrable (density w a b c e) (halfSpace 4))(hb:w.b<w.D):
 let I:=fun i=>∫X,derivativeDensity w i a b c e X ∂halfSpace 4
 I .ab+I .bc+I .be= -w.b*(w.b-4)*Dfun w a b c e:=by
 dsimp only
 rw [(actual_derivative_position w .ab h hL).2,
     (actual_derivative_position w .bc h hL).2,
     (actual_derivative_position w .be h hL).2,actual_unequal_profile w h hL]
 linear_combination externalScale w (orderedSix h)*b_profile_recurrence w h hL hb

#print axioms actual_b_row
#print axioms actual_position_row_b
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal
