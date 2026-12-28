import AdS5CFT4.Protected.UnequalFourMarkedProfile
import AdS5CFT4.Protected.DerivativeContactKernel

/-! Actual original AdS contact mark eta_ij (the derivative contraction
already computed from true Poincare metric) in arbitrary unequal
weights. One or two marked legs are literally raised in the bulk,
with absolute L1 inherited from the original positive D density.
Thus arbitrary marked position and real Mellin transformations
below apply to the original mixed vector and tensor contact terms. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open Real MeasureTheory Set Filter Mellin

def pointPair(e0:Edge)(a b c e:E4):E4×E4:=match e0 with
 | .ab=>(a,b)|.ac=>(a,c)|.ae=>(a,e)|.bc=>(b,c)|.be=>(b,e)|.ce=>(c,e)
def markFactor(e0:Edge)(a b c e:E4)(P:Point 4):ℝ:=Derivative.eta (pointPair e0 a b c e).1 (pointPair e0 a b c e).2 P
def markedDensity(w:Weights)(e0:Edge)(a b c e:E4)(P:Point 4):ℝ:=markFactor e0 a b c e P*density w a b c e P
lemma edgeDist_read(e0:Edge){a b c e:E4}(h:separated a b c e):edgeDist (orderedSix h) e0=dist (pointPair e0 a b c e).1 (pointPair e0 a b c e).2^2:=by cases e0 <;>rfl
lemma positive_edgeDist(e0:Edge)(s:Six):0<edgeDist s e0:=by cases e0 <;>first | exact s.h1 | exact s.h2 | exact s.h3 | exact s.h4 | exact s.h5 | exact s.h6
lemma markFactor_nonneg(e0:Edge)(a b c e:E4)(P:Point 4)(hz:0<P.1):0≤markFactor e0 a b c e P:=by unfold markFactor Derivative.eta den;positivity
lemma markFactor_le(e0:Edge)(a b c e:E4){P:Point 4}(hz:0<P.1):markFactor e0 a b c e P≤1:=Derivative.eta_le _ _ hz
lemma markFactor_meas(e0:Edge)(a b c e:E4):Measurable (markFactor e0 a b c e):=by unfold markFactor Derivative.eta den;fun_prop
lemma eta_kernels(i j:E4){P:Point 4}(hz:0<P.1):Derivative.eta i j P=dist i j^2*Kraw 1 P.1 P.2 i*Kraw 1 P.1 P.2 j:=by
 unfold Derivative.eta den Kraw;rw [rpow_one,rpow_one,add_comm (P.1^2) (dist P.2 i^2),add_comm (P.1^2) (dist P.2 j^2)]
lemma kernel_raise(d:ℝ){P:Point 4}(hz:0<P.1)(a:E4):Kraw (d+1) P.1 P.2 a=Kraw d P.1 P.2 a*Kraw 1 P.1 P.2 a:=by
 unfold Kraw;rw [rpow_add (by positivity)]

theorem actual_raised_density(w:Weights)(e0:Edge){a b c e:E4}(h:separated a b c e){P:Point 4}(hz:0<P.1):
 markedDensity w e0 a b c e P=edgeDist (orderedSix h) e0*density (raised w e0) a b c e P:=by
 unfold markedDensity markFactor
 rw [eta_kernels _ _ hz,edgeDist_read e0 h]
 cases e0 <;>simp [pointPair,density,raised,Edge.incA,Edge.incB,Edge.incC,Edge.incE,kernel_raise _ hz] <;>ring

theorem actual_mark_L1(w:Weights)(e0:Edge)(a b c e:E4)(h:Integrable (density w a b c e) (halfSpace 4)):
 Integrable (markedDensity w e0 a b c e) (halfSpace 4):=by
 apply h.mono' ((markFactor_meas e0 a b c e).mul (by unfold density Kraw;fun_prop)).aestronglyMeasurable
 filter_upwards [Derivative.positive_height] with P hz
 change ‖markFactor e0 a b c e P*density w a b c e P‖≤density w a b c e P
 rw [Real.norm_of_nonneg (mul_nonneg (markFactor_nonneg e0 a b c e P hz) (density_pos w a b c e hz).le)]
 exact (mul_le_mul_of_nonneg_right (markFactor_le e0 a b c e hz) (density_pos w a b c e hz).le).trans_eq (one_mul _)

theorem actual_raised_L1(w:Weights)(e0:Edge){a b c e:E4}(h:separated a b c e)
 (hL:Integrable (density w a b c e) (halfSpace 4)):Integrable (density (raised w e0) a b c e) (halfSpace 4):=by
 have H:=actual_mark_L1 w e0 a b c e hL
 have G:=positive_edgeDist e0 (orderedSix h)
 apply (H.const_mul (edgeDist (orderedSix h) e0)⁻¹).congr
 filter_upwards [Derivative.positive_height] with P hz
 rw [actual_raised_density w e0 h hz,←mul_assoc,inv_mul_cancel₀ G.ne',one_mul]

theorem actual_marked_integral(w:Weights)(e0:Edge){a b c e:E4}(h:separated a b c e)
 (hL:Integrable (density w a b c e) (halfSpace 4)):
 let s:=orderedSix h
 (∫P,markedDensity w e0 a b c e P ∂halfSpace 4)=amplitudeScale (raised w e0)*externalScale w s*markedProfile w e0 s.crossU s.crossV:=by
 dsimp only
 rw [integral_congr_ae (Derivative.positive_height.mono fun _ hz=>actual_raised_density w e0 h hz),integral_const_mul]
 exact actual_marked_position w e0 h (actual_raised_L1 w e0 h hL)

def doubleDensity(w:Weights)(e1 e2:Edge)(a b c e:E4)(P:Point 4):ℝ:=markFactor e1 a b c e P*markFactor e2 a b c e P*density w a b c e P

def doubleProfile(w:Weights)(e1 e2:Edge)(U V:ℝ):ℝ:=bias e1 U V*markedProfile (raised w e1) e2 U V
lemma double_raised(w:Weights)(e1 e2:Edge){a b c e:E4}(h:separated a b c e){P:Point 4}(hz:0<P.1):
 doubleDensity w e1 e2 a b c e P=edgeDist (orderedSix h) e1*markedDensity (raised w e1) e2 a b c e P:=by
 unfold doubleDensity
 calc _=markFactor e2 a b c e P*markedDensity w e1 a b c e P:=by unfold markedDensity;ring
      _=_:=by rw [actual_raised_density w e1 h hz];unfold markedDensity;ring

theorem actual_double_marked_integral(w:Weights)(e1 e2:Edge){a b c e:E4}(h:separated a b c e)
 (hL:Integrable (density w a b c e) (halfSpace 4)):
 let s:=orderedSix h
 (∫P,doubleDensity w e1 e2 a b c e P ∂halfSpace 4)=
 amplitudeScale (raised (raised w e1) e2)*externalScale w s*doubleProfile w e1 e2 s.crossU s.crossV:=by
 dsimp only
 let s:=orderedSix h
 rw [integral_congr_ae (Derivative.positive_height.mono fun _ hz=>double_raised w e1 e2 h hz),integral_const_mul,
   actual_marked_integral (raised w e1) e2 h (actual_raised_L1 w e1 h hL)]
 change _=amplitudeScale (raised (raised w e1) e2)*externalScale w s*doubleProfile w e1 e2 s.crossU s.crossV
 rw [externalScale_raised]
 calc _=amplitudeScale (raised (raised w e1) e2)*externalScale w s*(edgeDist s e1*(s.sy^e1.incB*s.sz^e1.incC*s.sx^e1.incE*s.F^(-(1:ℝ))))*markedProfile (raised w e1) e2 s.crossU s.crossV:=by ring
      _=_:=by rw [actual_edge_distance_calibration];unfold doubleProfile;ring

def doubleTransform(b:RealStrip)(e1 e2:Edge):ℝ:=∫uv:Pair,uv.1^(b.s-1)*uv.2^(b.t-1)*doubleProfile b.w e1 e2 uv.1 uv.2 ∂pairs
lemma actual_double_transform(b:RealStrip)(e1 e2:Edge):doubleTransform b e1 e2=transform (rise (rise b e1) e2):=by
 rw [←actual_marked_transform (rise b e1) e2]
 unfold doubleTransform markedTransform;apply integral_congr_ae
 filter_upwards [uvPositive] with uv H
 obtain ⟨hU,hV⟩:=H
 unfold doubleProfile bias
 change uv.1^(b.s-1)*uv.2^(b.t-1)*(uv.1^(e1.mark .be)*uv.2^(e1.mark .ae)*markedProfile (raised b.w e1) e2 uv.1 uv.2)=
   uv.1^(riseS b e1-1)*uv.2^(riseT b e1-1)*markedProfile (raised b.w e1) e2 uv.1 uv.2
 unfold riseS riseT
 rw [show b.s+e1.mark .be-1=(b.s-1)+e1.mark .be by ring,show b.t+e1.mark .ae-1=(b.t-1)+e1.mark .ae by ring,rpow_add hU,rpow_add hV];ring

theorem actual_double_mellin_coefficient(b:RealStrip)(e1 e2:Edge):
 amplitudeScale (raised (raised b.w e1) e2)*doubleTransform b e1 e2=
 mellinConstant (raised (raised b.w e1) e2)*gammaSix b*delta b e1*(delta b e2+e1.mark e2):=by
 rw [actual_double_transform]
 change amplitudeScale (rise (rise b e1) e2).w*transform (rise (rise b e1) e2)=_
 rw [actual_unequal_mellin_coefficient,actual_double_gamma]
 change mellinConstant (raised (raised b.w e1) e2)*(gammaSix b*delta b e1*(delta b e2+e1.mark e2))=_
 ring
#print axioms actual_raised_density
#print axioms actual_marked_integral
#print axioms actual_double_marked_integral
#print axioms actual_double_mellin_coefficient
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal
