import AdS5CFT4.Protected.UnequalFourProjective

/-! Actual strict real double Mellin strip for general unequal
positive weights. The six independent Gamma slots are
BE=s, AE=t, CE=k, AB=h, BC=j, AC=l, with the four original
row-sum constraints. Every intermediary Beta integral is in its
literal convergent range. This does not assert analytic continuation
or a Mellin-Barnes contour. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open Real MeasureTheory Set Filter

structure RealStrip where
 w:Weights
 s:ℝ
 t:ℝ
 hs:0<s
 ht:0<t
 hk:0<w.e-s-t
 hh:0<w.D-w.c-s-t
 hj:0<w.b+w.c-w.D+t
 hl:0<w.D-w.e-w.b+s
namespace RealStrip
def k(b:RealStrip):ℝ:=b.w.e-b.s-b.t
def h(b:RealStrip):ℝ:=b.w.D-b.w.c-b.s-b.t
def j(b:RealStrip):ℝ:=b.w.b+b.w.c-b.w.D+b.t
def l(b:RealStrip):ℝ:=b.w.D-b.w.e-b.w.b+b.s
def xB(b:RealStrip):ℝ:=b.w.D-b.w.e
def zA(b:RealStrip):ℝ:=b.w.c-b.w.e+b.s+b.t
def pairH(b:RealStrip):ℝ:=b.w.D-b.s-b.t
lemma k_pos(b:RealStrip):0<b.k:=b.hk
lemma h_pos(b:RealStrip):0<b.h:=b.hh
lemma j_pos(b:RealStrip):0<b.j:=b.hj
lemma l_pos(b:RealStrip):0<b.l:=b.hl
lemma zA_eq(b:RealStrip):b.zA=b.j+b.l:=by unfold zA j l;ring
lemma xB_eq(b:RealStrip):b.xB=b.zA+b.h:=by unfold xB zA h;ring
lemma pairH_eq(b:RealStrip):b.pairH=b.k+b.xB:=by unfold pairH k xB;ring
lemma zA_pos(b:RealStrip):0<b.zA:=by rw [zA_eq];exact add_pos b.j_pos b.l_pos
lemma xB_pos(b:RealStrip):0<b.xB:=by rw [xB_eq];exact add_pos b.zA_pos b.h_pos
lemma pairH_pos(b:RealStrip):0<b.pairH:=by rw [pairH_eq];exact add_pos b.k_pos b.xB_pos
lemma outer_pos(b:RealStrip):0<b.w.D-b.t:=by have H:=b.pairH_pos;unfold pairH at H;linarith [b.hs]
end RealStrip

def momentU(b:RealStrip)(x y z U V:ℝ):ℝ:=U^(b.s-1)*V^(b.t-1)*(Mellin.Q U V x y z)^(-b.w.D)
def coeff2(b:RealStrip):ℝ:=beta b.t (b.w.D-b.t)*beta b.s b.pairH
def residualU(b:RealStrip)(x y z:ℝ):ℝ:=x^(b.k-1)*y^(b.w.b-b.s-1)*z^(b.w.c-1)*(Mellin.P x y z)^(-b.pairH)
def coeff3(b:RealStrip):ℝ:=beta b.k b.xB*beta b.zA b.h*beta b.j b.l
lemma coeff2_pos(b:RealStrip):0<coeff2 b:=mul_pos (beta_pos b.ht b.outer_pos) (beta_pos b.hs b.pairH_pos)
lemma coeff3_pos(b:RealStrip):0<coeff3 b:=mul_pos (mul_pos (beta_pos b.k_pos b.xB_pos) (beta_pos b.zA_pos b.h_pos)) (beta_pos b.j_pos b.l_pos)
private lemma scaledBeta {A B u p:ℝ}(hA:0<A)(hB:0<B)(hu:0<u)(hp:0<p):
 (∫r,r^(u-1)*(A+B*r)^(-(u+p)) ∂rayMeasure)=A^(-p)*B^(-u)*beta u p:=by
 simpa only [mixedDen,add_comm p u,mul_comm B] using feynman hA hB hp hu

def afterV(b:RealStrip)(x y z U:ℝ):ℝ:=x^(-b.t)*beta b.t (b.w.D-b.t)*(U^(b.s-1)*(Mellin.P x y z+x*y*U)^(-(b.w.D-b.t)))
lemma actual_V(b:RealStrip){x y z U:ℝ}(hx:0<x)(hy:0<y)(hz:0<z)(hU:0<U):
 (∫V,momentU b x y z U V ∂rayMeasure)=afterV b x y z U:=by
 have EQ(V:ℝ):momentU b x y z U V= U^(b.s-1)*(V^(b.t-1)*((Mellin.P x y z+x*y*U)+x*V)^(-(b.t+(b.w.D-b.t)))):=by
  unfold momentU Mellin.Q Mellin.P
  rw [show -(b.t+(b.w.D-b.t))= -b.w.D by ring,show U*x*y+V*x+x*z+y*z+y+z=(x*z+y*z+y+z+x*y*U)+x*V by ring]
  ring
 simp_rw [EQ];rw [integral_const_mul,scaledBeta (by unfold Mellin.P;positivity) hx b.ht b.outer_pos]
 unfold afterV;ring
lemma actual_U(b:RealStrip){x y z:ℝ}(hx:0<x)(hy:0<y)(hz:0<z):
 (∫U,afterV b x y z U ∂rayMeasure)=coeff2 b*x^(-b.t)*(x*y)^(-b.s)*(Mellin.P x y z)^(-b.pairH):=by
 unfold afterV
 rw [integral_const_mul,show -(b.w.D-b.t)=-(b.s+b.pairH) by unfold RealStrip.pairH;ring,scaledBeta (by unfold Mellin.P;positivity) (mul_pos hx hy) b.hs b.pairH_pos]
 unfold coeff2;ring
lemma actual_pair(b:RealStrip){x y z:ℝ}(hx:0<x)(hy:0<y)(hz:0<z):
 (∫uv,momentU b x y z uv.1 uv.2 ∂pairs)=coeff2 b*x^(-b.t)*(x*y)^(-b.s)*(Mellin.P x y z)^(-b.pairH):=by
 apply Mellin.pair_eval (G:=afterV b x y z)
 · unfold Function.uncurry momentU Mellin.Q;fun_prop
 · intro U hU V hV;unfold momentU Mellin.Q;positivity
 · intro U hU;exact actual_V b hx hy hz hU
 · intro U hU;unfold afterV Mellin.P;have H:=beta_pos b.ht b.outer_pos;positivity
 · exact actual_U b hx hy hz
 · have H:=coeff2_pos b;unfold Mellin.P;positivity

def weightsU(b:RealStrip)(a:Shape)(uv:Pair):ℝ:=uv.1^(b.s-1)*uv.2^(b.t-1)*shape b.w uv.1 uv.2 a

theorem actual_weighted_pair(b:RealStrip){a:Shape}(ha:a∈cone):
 (∫uv,weightsU b a uv ∂pairs)=coeff2 b*residualU b a.2.2 a.1 a.2.1:=by
 let x:=a.2.2;let y:=a.1;let z:=a.2.1
 have hx:0<x:=ha.2.2;have hy:0<y:=ha.1;have hz:0<z:=ha.2.1
 have EQ(uv:Pair):weightsU b a uv=(x^(b.w.e-1)*y^(b.w.b-1)*z^(b.w.c-1))*momentU b x y z uv.1 uv.2:=by unfold weightsU momentU shape x y z;ring
 simp_rw [EQ];rw [integral_const_mul,actual_pair b hx hy hz,mul_rpow hx.le hy.le]
 have X:x^(b.w.e-1)*x^(-b.t)*x^(-b.s)=x^(b.k-1):=by rw [←rpow_add hx,←rpow_add hx];congr 1;unfold RealStrip.k;ring
 have Y:y^(b.w.b-1)*y^(-b.s)=y^(b.w.b-b.s-1):=by rw [←rpow_add hy];congr 1;ring
 change _=coeff2 b*residualU b x y z
 unfold residualU;rw [←X,←Y];ring

def afterX(b:RealStrip)(y z:ℝ):ℝ:=beta b.k b.xB*y^(b.w.b-b.s-1)*(z^(b.zA-1)*(y+(1+y)*z)^(-b.xB))
def afterZ(b:RealStrip)(y:ℝ):ℝ:=beta b.k b.xB*beta b.zA b.h*(y^(b.j-1)*(1+y)^(-b.zA))
lemma actual_X(b:RealStrip){y z:ℝ}(hy:0<y)(hz:0<z):(∫x,residualU b x y z ∂rayMeasure)=afterX b y z:=by
 have E(x:ℝ):residualU b x y z=(y^(b.w.b-b.s-1)*z^(b.w.c-1))*(x^(b.k-1)*((y+(1+y)*z)+z*x)^(-(b.k+b.xB))):=by
  unfold residualU Mellin.P;rw [b.pairH_eq,show x*z+y*z+y+z=y+(1+y)*z+z*x by ring];ring
 simp_rw [E];rw [integral_const_mul,scaledBeta (by positivity) hz b.k_pos b.xB_pos]
 have Z:z^(b.w.c-1)*z^(-b.k)=z^(b.zA-1):=by rw [←rpow_add hz];congr 1;unfold RealStrip.k RealStrip.zA;ring
 rw [afterX,←Z];ring
lemma actual_Z(b:RealStrip){y:ℝ}(hy:0<y):(∫z,afterX b y z ∂rayMeasure)=afterZ b y:=by
 unfold afterX
 rw [integral_const_mul,show -b.xB=-(b.zA+b.h) by rw [b.xB_eq],scaledBeta hy (by positivity) b.zA_pos b.h_pos]
 have Y:y^(b.w.b-b.s-1)*y^(-b.h)=y^(b.j-1):=by rw [←rpow_add hy];congr 1;unfold RealStrip.h RealStrip.j;ring
 rw [afterZ,←Y];ring
lemma actual_Y(b:RealStrip):(∫y,afterZ b y ∂rayMeasure)=coeff3 b:=by
 have E(y:ℝ):afterZ b y=beta b.k b.xB*beta b.zA b.h*ray b.j b.l y:=by unfold afterZ ray;rw [b.zA_eq]
 simp_rw [E];rw [integral_const_mul,beta_ray b.j_pos b.l_pos];rfl
lemma actual_zx_pair(b:RealStrip){y:ℝ}(hy:0<y):(∫p,residualU b p.2 y p.1 ∂pairs)=afterZ b y:=by
 apply Mellin.pair_eval (F:=fun z x=>residualU b x y z) (G:=afterX b y)
 · unfold Function.uncurry residualU Mellin.P;fun_prop
 · intro z hz x hx;unfold residualU Mellin.P;positivity
 · intro z hz;exact actual_X b hy hz
 · intro z hz;unfold afterX;have P:=beta_pos b.k_pos b.xB_pos;positivity
 · exact actual_Z b hy
 · unfold afterZ;have P:=beta_pos b.k_pos b.xB_pos;have Q:=beta_pos b.zA_pos b.h_pos;positivity

lemma uvPositive:∀ᵐp:Pair ∂pairs,0<p.1∧0<p.2:=by
 have A:∀ᵐr:ℝ ∂rayMeasure,0<r:=ae_restrict_mem measurableSet_Ioi
 exact (Measure.quasiMeasurePreserving_fst.ae A).and (Measure.quasiMeasurePreserving_snd.ae A)

theorem actual_triple_residual(b:RealStrip):(∫a:Shape,residualU b a.2.2 a.1 a.2.1 ∂triples)=coeff3 b:=by
 let f(y:ℝ)(z:Pair):=residualU b z.2 y z.1
 have ar:∀ᵐy:ℝ ∂rayMeasure,0<y:=ae_restrict_mem measurableSet_Ioi
 have ee:(fun y=>∫p,f y p ∂pairs)=ᵐ[rayMeasure] afterZ b:=ar.mono (fun _ h=>actual_zx_pair b h)
 have H:Integrable (Function.uncurry f) triples:=by
  apply positive_fubini
  · unfold Function.uncurry f residualU Mellin.P;fun_prop
  · filter_upwards [ar] with y hy
    filter_upwards [uvPositive] with p hp
    obtain ⟨h1,h2⟩:=hp;unfold f residualU Mellin.P;positivity
  · filter_upwards [ar,ee] with y hy E
    rw [E];unfold afterZ;have P:=beta_pos b.k_pos b.xB_pos;have Q:=beta_pos b.zA_pos b.h_pos;positivity
  · rw [integral_congr_ae ee,actual_Y];exact coeff3_pos b
 change (∫a,Function.uncurry f a ∂triples)=coeff3 b
 rw [integral_prod _ H];exact (integral_congr_ae ee).trans (actual_Y b)
#print axioms actual_weighted_pair
#print axioms actual_triple_residual
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal
