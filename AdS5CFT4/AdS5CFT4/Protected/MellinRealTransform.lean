import AdS5CFT4.Protected.MellinBetaKernels

/-! # Exact double positive Mellin transform of the equal-weight contact profile
In the full real convergence triangle s,t,Δ−s−t>0 the answer is a product
of six Gamma factors divided by Γ(2Δ); the stripped contact amplitude has
no s,t dependence. All exchanges below have L¹ certificates. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open Real MeasureTheory Set Filter
private lemma scaledBeta {A B u p:ℝ} (hA:0<A) (hB:0<B) (hu:0<u) (hp:0<p) :
    (∫ r,r^(u-1)*(A+B*r)^(-(u+p)) ∂rayMeasure) = A^(-p)*B^(-u)*beta u p := by
  simpa only [mixedDen,add_comm p u,mul_comm B] using feynman hA hB hp hu

private def G1 (b:Strip) (y z : ℝ) := beta b.k b.d*y^(b.d-b.s-1)*
  (z^(b.s+b.t-1)*(y+(1+y)*z)^(-b.d))
private def G2 (b:Strip) (y : ℝ) := beta b.k b.d*beta (b.s+b.t) b.k*
  (y^(b.t-1)*(1+y)^(-(b.s+b.t)))

private lemma integrate_x (b:Strip) {y z:ℝ} (hy:0<y) (hz:0<z) :
    (∫ x,residual b x y z ∂rayMeasure)=G1 b y z := by
  have e (x:ℝ) : residual b x y z= (y^(b.d-b.s-1)*z^(b.d-1))*
    (x^(b.k-1)*((y+(1+y)*z)+z*x)^(-(b.k+b.d))) := by
    unfold residual P;rw [show x*z+y*z+y+z = y+(1+y)*z+z*x by ring];ring
  simp_rw [e];rw [integral_const_mul,scaledBeta (by positivity) hz b.hk b.hd]
  have H : z^(b.d-1)*z^(-b.k)=z^(b.s+b.t-1) := by rw [←rpow_add hz];congr 1;unfold Strip.k;ring
  rw [G1,←H];ring

private lemma integrate_z (b:Strip) {y:ℝ} (hy:0<y) :
    (∫ z,G1 b y z ∂rayMeasure)=G2 b y := by
  have K : b.s+b.t+b.k=b.d := by unfold Strip.k;ring
  unfold G1;rw [integral_const_mul,←K,scaledBeta hy (by positivity) (add_pos b.hs b.ht) b.hk,K]
  have H : y^(b.d-b.s-1)*y^(-b.k)=y^(b.t-1) := by rw [←rpow_add hy];congr 1;unfold Strip.k;ring
  rw [G2,←H];ring

private lemma integrate_y (b:Strip) : (∫ y,G2 b y ∂rayMeasure)=rC b := by
  have e (y:ℝ) : G2 b y=beta b.k b.d*beta (b.s+b.t) b.k*ray b.t b.s y := by
    rw [G2,ray,add_comm b.s b.t]
  simp_rw [e];rw [integral_const_mul,beta_ray b.ht b.hs];rfl

private lemma yz_pair (b:Strip) {y:ℝ} (hy:0<y) :
    (∫ p,residual b p.2 y p.1 ∂pairs)=G2 b y := by
  apply pair_eval (F:=fun z x=>residual b x y z) (G:=G1 b y)
  · unfold Function.uncurry residual P;fun_prop
  · intro z hz x hx;unfold residual P;positivity
  · intro z hz;exact integrate_x b hy hz
  · intro z hz;unfold G1;have Hb:=beta_pos b.hk b.hd;positivity
  · exact integrate_z b hy
  · unfold G2;have Hb:=beta_pos b.hk b.hd;have Hc:=beta_pos (add_pos b.hs b.ht) b.hk;positivity

theorem triple_residual (b:Strip) : (∫ a:Shape,residual b a.2.2 a.1 a.2.1 ∂triples)=rC b := by
  let f (y:ℝ) (z:Pair):=residual b z.2 y z.1
  have ar : ∀ᵐ y : ℝ ∂rayMeasure,0<y:=ae_restrict_mem measurableSet_Ioi
  have ap : ∀ᵐ p:Pair ∂pairs, 0<p.1 ∧ 0<p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae ar).and (Measure.quasiMeasurePreserving_snd.ae ar)
  have ee : (fun y=>∫ p,f y p ∂pairs)=ᵐ[rayMeasure] G2 b := ar.mono (fun _ h=>yz_pair b h)
  have H : Integrable (Function.uncurry f) triples := by
    apply positive_fubini
    · unfold Function.uncurry f residual P;fun_prop
    · filter_upwards [ar] with y hy;filter_upwards [ap] with p hp
      obtain ⟨h1,h2⟩:=hp;unfold f residual P;positivity
    · filter_upwards [ar,ee] with y hy h
      rw [h];unfold G2;have Hb:=beta_pos b.hk b.hd;have Hc:=beta_pos (add_pos b.hs b.ht) b.hk;positivity
    · rw [integral_congr_ae ee,integrate_y];exact rC_pos b
  change (∫ a,Function.uncurry f a ∂triples)=rC b
  rw [integral_prod _ H];exact (integral_congr_ae ee).trans (integrate_y b)

theorem gamma_product (b:Strip) : mC b*rC b=Gamma b.s^2*Gamma b.t^2*Gamma b.k^2/Gamma (2*b.d) := by
  unfold mC rC beta
  rw [show b.t+(2*b.d-b.t)=2*b.d by ring,show b.s+(b.k+b.d)=2*b.d-b.t by unfold Strip.k;ring,
    show b.s+b.t+b.k=b.d by unfold Strip.k;ring,add_comm b.t b.s]
  have h1 := (Gamma_pos_of_pos (show 0<2*b.d-b.t by linarith [b.sum_lt,b.hs,b.hd])).ne'
  have h2 := (Gamma_pos_of_pos (add_pos b.hk b.hd)).ne'
  have h3 := (Gamma_pos_of_pos (add_pos b.hs b.ht)).ne'
  have h4 := (Gamma_pos_of_pos b.hd).ne'
  have g (S T K D M L V W:ℝ) (hM:M≠0) (hD:D≠0) (hV:V≠0) (hW:W≠0) :
    T*W/L*(S*V/W)*(K*D/V*(M*K/D)*(T*S/M))=S^2*T^2*K^2/L := by
    by_cases hL : L=0
    · simp [hL]
    · field_simp <;> ring
  exact g _ _ _ _ _ _ _ _ h3 h4 h2 h1

/-- Projective scalar contact shape extended to the positive U,V quadrant.
The physical Euclidean four-point cross-ratios form a subset of this quadrant. -/
def profile (d U V:ℝ) := ∫ a,shape d U V a ∂triples
def transform (b:Strip) := ∫ uv:Pair,uv.1^(b.s-1)*uv.2^(b.t-1)*profile b.d uv.1 uv.2 ∂pairs

def weights (b:Strip) (a:Shape) (uv:Pair) := uv.1^(b.s-1)*uv.2^(b.t-1)*shape b.d uv.1 uv.2 a
theorem rectangular_weights (b:Strip) : Integrable (Function.uncurry (weights b)) (triples.prod pairs) := by
  have ar : ∀ᵐ y : ℝ ∂rayMeasure,0<y:=ae_restrict_mem measurableSet_Ioi
  have ap : ∀ᵐ p:Pair ∂pairs, 0<p.1 ∧ 0<p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae ar).and (Measure.quasiMeasurePreserving_snd.ae ar)
  have ee : (fun a=>∫ uv,weights b a uv ∂pairs)=ᵐ[triples] fun a=>mC b*residual b a.2.2 a.1 a.2.1 :=
    cone_ae.mono fun _ ha=>weighted_moment b ha
  apply positive_fubini
  · unfold Function.uncurry weights shape Q;fun_prop
  · filter_upwards [cone_ae] with a ha;filter_upwards [ap] with p hp
    have x : 0<a.2.2:=ha.2.2;have y : 0<a.1:=ha.1;have z : 0<a.2.1:=ha.2.1;obtain ⟨hU,hV⟩:=hp;unfold weights shape Q;positivity
  · filter_upwards [cone_ae,ee] with a ha h
    have x : 0<a.2.2:=ha.2.2;have y : 0<a.1:=ha.1;have z : 0<a.2.1:=ha.2.1
    rw [h];apply mul_pos (mC_pos b);unfold residual P;positivity
  · rw [integral_congr_ae ee,integral_const_mul,triple_residual];exact mul_pos (mC_pos b) (rC_pos b)

theorem real_mellin (b:Strip) : transform b = Gamma b.s^2*Gamma b.t^2*Gamma b.k^2/Gamma (2*b.d) := by
  let W:=weights b
  have ee : (fun a=>∫ uv,W a uv ∂pairs)=ᵐ[triples] fun a=>mC b*residual b a.2.2 a.1 a.2.1 :=
    cone_ae.mono fun _ ha=>weighted_moment b ha
  have H : Integrable (Function.uncurry W) (triples.prod pairs) := rectangular_weights b
  unfold transform profile
  conv_lhs => enter [2,p];rw [←integral_const_mul]
  change (∫ uv,(∫ a,W a uv ∂triples) ∂pairs)=_
  rw [←integral_integral_swap H,integral_congr_ae ee,integral_const_mul,triple_residual,gamma_product]

end AdS5CFT4.Protected.Witten.Contact.Four.Mellin
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.Mellin.real_mellin
