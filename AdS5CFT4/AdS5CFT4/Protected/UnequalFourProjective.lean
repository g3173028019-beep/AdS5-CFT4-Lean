import AdS5CFT4.Protected.UnequalFourSchwinger
import AdS5CFT4.Protected.MixedExchangeProjective

/-! General unequal positive external weights, original positive
projective scale and physical distance calibration. The six metric
distances are used in their actual ordered slots; shape weights and
Jacobian retain the individual Δ_i. All parameters are real positive. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open Real MeasureTheory Set Filter Mellin

def projective(w:Weights)(a b c e:E4)(u:Shape):ℝ:=lengths w (coords 1 u)*(projectiveQ a b c e u)^(-w.D)
lemma projective_scale_point(w:Weights)(a b c e:E4){r:ℝ}(hr:0<r){u:Shape}(hu:u∈cone):
 pull (sch w a b c e) r u=lengths w (coords 1 u)*(T (coords 1 u))^(-w.D)*
 aux w.D (projectiveQ a b c e u/T (coords 1 u)) r:=by
 let TT:=T (coords 1 u);let QQ:=projectiveQ a b c e u
 have ht:0<TT:=T_pos ⟨zero_lt_one,hu.1,hu.2.1,hu.2.2⟩
 have hT:T (coords r (r • u))=r*TT:=by unfold TT T coords;change r+r*u.1+r*u.2.1+r*u.2.2=r*(1+u.1+u.2.1+u.2.2);ring
 have hQ:pairsQ (coords r (r • u)) a b c e=r^2*QQ:=by unfold QQ projectiveQ pairsQ coords;dsimp;ring
 have hL:lengths w (coords r (r • u))=r^(2*w.D-4)*lengths w (coords 1 u):=by
  unfold lengths coords
  change r^(w.a-1)*(r*u.1)^(w.b-1)*(r*u.2.1)^(w.c-1)*(r*u.2.2)^(w.e-1)=
    r^(2*w.D-4)*(1^(w.a-1)*u.1^(w.b-1)*u.2.1^(w.c-1)*u.2.2^(w.e-1))
  rw [mul_rpow hr.le hu.1.le,mul_rpow hr.le hu.2.1.le,mul_rpow hr.le hu.2.2.le,one_rpow]
  have R:r^(w.a-1)*r^(w.b-1)*r^(w.c-1)*r^(w.e-1)=r^(2*w.D-4):=by rw [←rpow_add hr,←rpow_add hr,←rpow_add hr];congr 1;unfold Weights.D;ring
  rw [←R];ring
 have hPow:r^3*r^(2*w.D-4)*r^(-w.D)=r^(w.D-1):=by rw [←rpow_natCast,←rpow_add hr,←rpow_add hr];congr 1;norm_num;ring
 have he: -(r^2*QQ/(r*TT))= -((QQ/TT)*r):=by field_simp [hr.ne',ht.ne'] <;>ring
 rw [pull,sch,hL,hT,hQ,he,mul_rpow hr.le ht.le,aux,←hPow];ring
lemma actual_projective_scale(w:Weights){a b c e:E4}(h:separated a b c e){u:Shape}(hu:u∈cone):
 (∫r,pull (sch w a b c e) r u ∂rayMeasure)=Gamma w.D*projective w a b c e u:=by
 have T0:0<T (coords 1 u):=T_pos ⟨zero_lt_one,hu.1,hu.2.1,hu.2.2⟩
 have Q0:=projectiveQ_pos h hu
 rw [integral_congr_ae ((ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).mono (fun _ hr=>projective_scale_point w a b c e hr hu)),
   integral_const_mul,aux_int (by linarith [w.hD]) (div_pos Q0 T0),div_rpow Q0.le T0.le,projective]
 field_simp [show (T (coords 1 u))^(-w.D)≠0 by positivity] <;>ring

def amplitudeScale(w:Weights):ℝ:=π^2*Gamma (w.D-2)*Gamma w.D/(2*w.gammaNorm)
theorem actual_unequal_projective(w:Weights){a b c e:E4}(h:separated a b c e)(hL:Integrable (density w a b c e) (halfSpace 4)):
 Dfun w a b c e=amplitudeScale w*∫u,projective w a b c e u ∂triples:=by
 rw [actual_unequal_schwinger w a b c e hL,projective_swap (by unfold sch lengths T pairsQ;fun_prop) (actual_unequal_schwinger_L1 w a b c e hL),
    integral_congr_ae (cone_ae.mono (fun _ hu=>actual_projective_scale w h hu)),integral_const_mul]
 unfold amplitudeScale;ring

/-- Ordered distance polynomial: the source labels are kept as given. -/
def orderedSix{a b c e:E4}(h:separated a b c e):Six:=AdS5CFT4.Protected.Witten.MixedExchange.sixMixed h
def shape(w:Weights)(U V:ℝ)(u:Shape):ℝ:=u.1^(w.b-1)*u.2.1^(w.c-1)*u.2.2^(w.e-1)*(Mellin.Q U V u.2.2 u.1 u.2.1)^(-w.D)
def profile(w:Weights)(U V:ℝ):ℝ:=∫u,shape w U V u ∂triples
def externalScale(w:Weights)(s:Six):ℝ:=s.sy^w.b*s.sz^w.c*s.sx^w.e*s.F^(-w.D)
lemma raw_shape(w:Weights){a b c e:E4}(h:separated a b c e)(u:Shape):
 projective w a b c e u=u.1^(w.b-1)*u.2.1^(w.c-1)*u.2.2^(w.e-1)*((orderedSix h).rawQ u)^(-w.D):=by
 unfold projective projectiveQ lengths orderedSix AdS5CFT4.Protected.Witten.MixedExchange.sixMixed Six.rawQ pairsQ coords
 dsimp;rw [one_rpow];ring_nf
lemma actual_diagonal_weight(w:Weights){a b c e:E4}(h:separated a b c e){u:Shape}(hu:u∈cone):
 let s:=orderedSix h
 s.sy*s.sz*s.sx*projective w a b c e (s.sy*u.1,(s.sz*u.2.1,s.sx*u.2.2))=externalScale w s*shape w s.crossU s.crossV u:=by
 dsimp only
 let s:=orderedSix h
 have syP:0<s.sy:=div_pos s.h2 s.h4
 have szP:0<s.sz:=div_pos s.h1 s.h4
 have sxP:0<s.sx:=div_pos s.h2 s.h6
 have FP:0<s.F:=div_pos (mul_pos s.h1 s.h2) s.h4
 have UP:0<s.crossU:=div_pos (mul_pos s.h2 s.h5) (mul_pos s.h1 s.h6)
 have VP:0<s.crossV:=div_pos (mul_pos s.h3 s.h4) (mul_pos s.h1 s.h6)
 have X:0<u.2.2:=hu.2.2
 have Y:0<u.1:=hu.1
 have Z:0<u.2.1:=hu.2.1
 have QP:0<Mellin.Q s.crossU s.crossV u.2.2 u.1 u.2.1:=by unfold Mellin.Q;positivity
 change s.sy*s.sz*s.sx*projective w a b c e (s.sy*u.1,(s.sz*u.2.1,s.sx*u.2.2))=_
 rw [raw_shape w h]
 change s.sy*s.sz*s.sx*((s.sy*u.1)^(w.b-1)*(s.sz*u.2.1)^(w.c-1)*(s.sx*u.2.2)^(w.e-1)*(s.rawQ (s.sy*u.1,(s.sz*u.2.1,s.sx*u.2.2)))^(-w.D))=_
 rw [s.qcal,mul_rpow syP.le Y.le,mul_rpow szP.le Z.le,mul_rpow sxP.le X.le,mul_rpow FP.le QP.le]
 have A:s.sy^(w.b-1)*s.sy=s.sy^w.b:=by rw [←rpow_add_one syP.ne',sub_add_cancel]
 have B:s.sz^(w.c-1)*s.sz=s.sz^w.c:=by rw [←rpow_add_one szP.ne',sub_add_cancel]
 have C:s.sx^(w.e-1)*s.sx=s.sx^w.e:=by rw [←rpow_add_one sxP.ne',sub_add_cancel]
 unfold externalScale shape;rw [←A,←B,←C];ring

theorem actual_unequal_profile(w:Weights){a b c e:E4}(h:separated a b c e)(hL:Integrable (density w a b c e) (halfSpace 4)):
 let s:=orderedSix h
 Dfun w a b c e=amplitudeScale w*externalScale w s*profile w s.crossU s.crossV:=by
 dsimp only
 let s:=orderedSix h
 rw [actual_unequal_projective w h hL,diagonal_integral (div_pos s.h2 s.h4) (div_pos s.h1 s.h4) (div_pos s.h2 s.h6)]
 change amplitudeScale w*(∫u,s.sy*s.sz*s.sx*projective w a b c e (s.sy*u.1,(s.sz*u.2.1,s.sx*u.2.2)) ∂triples)=amplitudeScale w*externalScale w s*profile w s.crossU s.crossV
 rw [integral_congr_ae (cone_ae.mono fun _ hu=>actual_diagonal_weight w h hu),integral_const_mul]
 unfold profile;ring
#print axioms actual_unequal_projective
#print axioms actual_unequal_profile
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal
