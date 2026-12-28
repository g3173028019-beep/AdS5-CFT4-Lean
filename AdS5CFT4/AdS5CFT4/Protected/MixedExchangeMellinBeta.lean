import AdS5CFT4.Protected.MixedExchangeMellinShape

/-! Actual real Mellin integrability of the mixed scalar exchange
projective profile. Use the genuine positive two-variable beta
kernel at d=(p+1)/2, shifted s→s−1. Then integrate the remaining
three actual positive parameters with the unequal weights, not a
formal meromorphic amplitude supplied in advance. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten.Contact AdS5CFT4.Protected.Witten.Contact.Four Mellin

structure MixedStrip where
 p:ℝ
 s:ℝ
 t:ℝ
 hp:2≤p
 hs:1<s
 ht:0<t
 hst:s+t<2
namespace MixedStrip
def k(b:MixedStrip):ℝ:=b.p-b.s-b.t
def l(b:MixedStrip):ℝ:=2-b.s-b.t
lemma hk(b:MixedStrip):0<b.k:=by unfold k;linarith [b.hp,b.hst]
lemma hl(b:MixedStrip):0<b.l:=by unfold l;linarith [b.hst]
def strip(b:MixedStrip):Strip:=⟨(b.p+1)/2,b.s-1,b.t,by linarith [b.hs],b.ht,by linarith [b.hp,b.hst]⟩
end MixedStrip

lemma uvM_positive:∀ᵐ p:Pair ∂pairs,0<p.1∧0<p.2:=by
 have h:∀ᵐ r:ℝ ∂rayMeasure,0<r:=ae_restrict_mem measurableSet_Ioi
 exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

def weightsM(b:MixedStrip)(a:Shape)(uv:Pair):ℝ:=uv.1^(b.s-1)*uv.2^(b.t-1)*(shapeMixed b.p uv.1 uv.2 a/uv.1)
def residualM(b:MixedStrip)(x y z:ℝ):ℝ:=x^(b.k-1)*y^(1-b.s)*z^(b.p-1)*(P x y z)^(-(b.k+2))
def mCM(b:MixedStrip):ℝ:=mC b.strip
def rCM(b:MixedStrip):ℝ:=beta b.k 2*beta (b.s+b.t) b.l*beta b.t b.s
lemma mCM_pos(b:MixedStrip):0<mCM b:=mC_pos b.strip
lemma rCM_pos(b:MixedStrip):0<rCM b:=mul_pos (mul_pos (beta_pos b.hk (by norm_num)) (beta_pos (by linarith [b.hs,b.ht]) b.hl)) (beta_pos b.ht (by linarith [b.hs]))

theorem actual_pair_Mellin(b:MixedStrip){a:Shape}(ha:a∈cone):
 (∫uv,weightsM b a uv ∂pairs)=mCM b*residualM b a.2.2 a.1 a.2.1:=by
 let x:=a.2.2;let y:=a.1;let z:=a.2.1
 have hx:0<x:=ha.2.2;have hy:0<y:=ha.1;have hz:0<z:=ha.2.1
 have EQ:∀ᵐ uv:Pair ∂pairs,weightsM b a uv=x^(b.p-2)*z^(b.p-1)*moment b.strip x y z uv.1 uv.2:=by
  filter_upwards [uvM_positive] with uv h
  obtain ⟨hU,hV⟩:=h
  unfold weightsM shapeMixed moment MixedStrip.strip
  dsimp [x,y,z]
  have R:uv.1^(b.s-1)/uv.1=uv.1^(b.s-1-1):=by rw [div_eq_mul_inv,←rpow_neg_one,←rpow_add hU];congr 1 <;>ring
  rw [show -2*((b.p+1)/2)=-(b.p+1) by ring,←R];field_simp [hU.ne'] <;>ring
 rw [integral_congr_ae EQ,integral_const_mul,pairMoment b.strip hx hy hz,mul_rpow hx.le hy.le]
 have X:x^(b.p-2)*x^(-b.strip.t)*x^(-b.strip.s)=x^(b.k-1):=by rw [←rpow_add hx,←rpow_add hx];congr 1;unfold MixedStrip.strip MixedStrip.k;ring
 have Y:y^(-b.strip.s)=y^(1-b.s):=by unfold MixedStrip.strip;congr 1;ring
 have Z: -(b.strip.k+b.strip.d)= -(b.k+2):=by unfold MixedStrip.k Strip.k MixedStrip.strip;ring
 change _=mCM b*residualM b x y z
 unfold mCM residualM;rw [←X,←Y,←Z];ring

private lemma scaledBeta {A B u p:ℝ}(hA:0<A)(hB:0<B)(hu:0<u)(hp:0<p):
 (∫r,r^(u-1)*(A+B*r)^(-(u+p)) ∂rayMeasure)=A^(-p)*B^(-u)*beta u p:=by
 simpa only [mixedDen,add_comm p u,mul_comm B] using feynman hA hB hp hu

def G1(b:MixedStrip)(y z:ℝ):ℝ:=beta b.k 2*y^(1-b.s)*(z^(b.s+b.t-1)*(y+(1+y)*z)^(-(2:ℝ)))
def G2(b:MixedStrip)(y:ℝ):ℝ:=beta b.k 2*beta (b.s+b.t) b.l*(y^(b.t-1)*(1+y)^(-(b.s+b.t)))
lemma actual_x_integral(b:MixedStrip){y z:ℝ}(hy:0<y)(hz:0<z):(∫x,residualM b x y z ∂rayMeasure)=G1 b y z:=by
 have EQ(x:ℝ):residualM b x y z=(y^(1-b.s)*z^(b.p-1))*(x^(b.k-1)*((y+(1+y)*z)+z*x)^(-(b.k+2))):=by
  unfold residualM P;rw [show x*z+y*z+y+z=y+(1+y)*z+z*x by ring];ring
 simp_rw [EQ];rw [integral_const_mul,scaledBeta (by positivity) hz b.hk (by norm_num)]
 have Z:z^(b.p-1)*z^(-b.k)=z^(b.s+b.t-1):=by rw [←rpow_add hz];congr 1;unfold MixedStrip.k;ring
 rw [G1,←Z];ring
lemma actual_z_integral(b:MixedStrip){y:ℝ}(hy:0<y):(∫z,G1 b y z ∂rayMeasure)=G2 b y:=by
 have H:b.s+b.t+b.l=2:=by unfold MixedStrip.l;ring
 unfold G1
 rw [integral_const_mul,show -(2:ℝ)=-(b.s+b.t+b.l) by rw [H],scaledBeta hy (by positivity) (by linarith [b.hs,b.ht]) b.hl]
 have Y:y^(1-b.s)*y^(-b.l)=y^(b.t-1):=by rw [←rpow_add hy];congr 1;unfold MixedStrip.l;ring
 rw [G2,←Y];ring
lemma actual_y_integral(b:MixedStrip):(∫y,G2 b y ∂rayMeasure)=rCM b:=by
 have E(y:ℝ):G2 b y=beta b.k 2*beta (b.s+b.t) b.l*ray b.t b.s y:=by unfold G2 ray;rw [add_comm b.t b.s]
 simp_rw [E];rw [integral_const_mul,beta_ray b.ht (by linarith [b.hs])];rfl
lemma actual_zx_pair(b:MixedStrip){y:ℝ}(hy:0<y):(∫p,residualM b p.2 y p.1 ∂pairs)=G2 b y:=by
 apply pair_eval (F:=fun z x=>residualM b x y z) (G:=G1 b y)
 · unfold Function.uncurry residualM P;fun_prop
 · intro z hz x hx;unfold residualM P;positivity
 · intro z hz;exact actual_x_integral b hy hz
 · intro z hz;unfold G1;have h:=beta_pos b.hk (by norm_num:0<(2:ℝ));positivity
 · exact actual_z_integral b hy
 · unfold G2;have h:=beta_pos b.hk (by norm_num:0<(2:ℝ));have j:=beta_pos (show 0<b.s+b.t by linarith [b.hs,b.ht]) b.hl;positivity

theorem actual_triple_Mellin(b:MixedStrip):(∫a:Shape,residualM b a.2.2 a.1 a.2.1 ∂triples)=rCM b:=by
 let f (y:ℝ)(z:Pair):=residualM b z.2 y z.1
 have ar:∀ᵐy:ℝ ∂rayMeasure,0<y:=ae_restrict_mem measurableSet_Ioi
 have ee:(fun y=>∫p,f y p ∂pairs)=ᵐ[rayMeasure] G2 b:=ar.mono (fun _ h=>actual_zx_pair b h)
 have H:Integrable (Function.uncurry f) triples:=by
  apply positive_fubini
  · unfold Function.uncurry f residualM P;fun_prop
  · filter_upwards [ar] with y hy
    filter_upwards [uvM_positive] with p hp
    obtain ⟨h1,h2⟩:=hp;unfold f residualM P;positivity
  · filter_upwards [ar,ee] with y hy E
    rw [E];unfold G2;have h:=beta_pos b.hk (by norm_num:0<(2:ℝ));have j:=beta_pos (show 0<b.s+b.t by linarith [b.hs,b.ht]) b.hl;positivity
  · rw [integral_congr_ae ee,actual_y_integral];exact rCM_pos b
 change (∫a,Function.uncurry f a ∂triples)=_
 rw [integral_prod _ H];exact (integral_congr_ae ee).trans (actual_y_integral b)
#print axioms actual_pair_Mellin
#print axioms actual_triple_Mellin
end AdS5CFT4.Protected.Witten.MixedExchange
