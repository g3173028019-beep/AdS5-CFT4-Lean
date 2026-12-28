import AdS5CFT4.Protected.ProjectiveFourD

/-! # Real Mellin strip for the projective contact diagram
The positive Mellin variables s,t satisfy k=Δ−s−t>0. We perform the two
positive real Mellin integrals and the three auxiliary shape integrations
by genuine beta integrals, with no invocation of Mellin-Barnes inversion. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open Real MeasureTheory Set Filter
structure Strip where
  d : ℝ
  s : ℝ
  t : ℝ
  hs : 0<s
  ht : 0<t
  sum_lt : s+t<d
namespace Strip
def k (b:Strip) := b.d-b.s-b.t
lemma hk (b:Strip) : 0<b.k := by unfold k;linarith [b.sum_lt]
lemma hd (b:Strip) : 0<b.d := by linarith [b.hs,b.ht,b.sum_lt]
end Strip

/-- With x the final integration, y first, z second, this choice of shape
coordinates makes the remaining three beta contractions sequential. -/
def Q (U V x y z:ℝ) := U*x*y+V*x+x*z+y*z+y+z
def P (x y z:ℝ) := x*z+y*z+y+z
def shape (d U V :ℝ) (a:Shape) := a.2.2^(d-1)*a.1^(d-1)*a.2.1^(d-1)*
  (Q U V a.2.2 a.1 a.2.1)^(-2*d)
def moment (b:Strip) (x y z U V:ℝ) :=
  U^(b.s-1)*V^(b.t-1)*Q U V x y z^(-2*b.d)
def residual (b:Strip) (x y z:ℝ) :=
  x^(b.k-1)*y^(b.d-b.s-1)*z^(b.d-1)*(P x y z)^(-(b.k+b.d))
def mC (b:Strip) := beta b.t (2*b.d-b.t)*beta b.s (b.k+b.d)
def rC (b:Strip) := beta b.k b.d*beta (b.s+b.t) b.k*beta b.t b.s
lemma mC_pos (b:Strip) : 0<mC b := by
  exact mul_pos (beta_pos b.ht (by linarith [b.sum_lt,b.hs,b.hd])) (beta_pos b.hs (add_pos b.hk b.hd))
lemma rC_pos (b:Strip) : 0<rC b :=
  mul_pos (mul_pos (beta_pos b.hk b.hd) (beta_pos (add_pos b.hs b.ht) b.hk)) (beta_pos b.ht b.hs)

private lemma basic {A B u p:ℝ} (hA:0<A) (hB:0<B) (hu:0<u) (hp:0<p) :
    (∫ r,r^(u-1)*(A+B*r)^(-(u+p)) ∂rayMeasure) = A^(-p)*B^(-u)*beta u p := by
  simpa only [mixedDen,add_comm p u,mul_comm B] using feynman hA hB hp hu

/-- Positive rectangular-product Fubini, with an independently evaluated
inner and outer integral. Neither measurability nor nonzero is assumed by convention. -/
theorem pair_eval {F:ℝ→ℝ→ℝ} {G:ℝ→ℝ} {c:ℝ} (hm:Measurable (Function.uncurry F))
    (hn:∀ x,0<x→∀ y,0<y→0≤F x y) (hi:∀ x,0<x→(∫ y,F x y ∂rayMeasure)=G x)
    (hG:∀ x,0<x→0<G x) (he:(∫ x,G x ∂rayMeasure)=c) (hc:0<c) :
    (∫ p,F p.1 p.2 ∂pairs)=c := by
  have ar : ∀ᵐ r : ℝ ∂rayMeasure,0<r := ae_restrict_mem measurableSet_Ioi
  have ae := ar.mono (fun x hx=>hi x hx)
  have H : Integrable (Function.uncurry F) pairs := by
    apply positive_fubini _ hm
    · exact ar.mono (fun x hx=>ar.mono (fun y hy=>hn x hx y hy))
    · exact ar.mono (fun x hx=>hi x hx ▸ hG x hx)
    · rw [integral_congr_ae ae,he];exact hc
  change (∫ p,Function.uncurry F p ∂pairs)=c
  rw [integral_prod _ H];exact (integral_congr_ae ae).trans he

private def afterV (b:Strip) (x y z U:ℝ) :=
  x^(-b.t)*beta b.t (2*b.d-b.t)*(U^(b.s-1)*(P x y z+(x*y)*U)^(-(2*b.d-b.t)))
private lemma integrate_V (b:Strip) {x y z U:ℝ} (hx:0<x) (hy:0<y) (hz:0<z) (hU:0<U) :
    (∫ V,moment b x y z U V ∂rayMeasure)=afterV b x y z U := by
  have e (V:ℝ) : moment b x y z U V=U^(b.s-1)*(V^(b.t-1)*((P x y z+x*y*U)+x*V)^(-(b.t+(2*b.d-b.t)))) := by
    unfold moment Q P
    rw [show -(b.t+(2*b.d-b.t))= -2*b.d by ring]
    have K : U*x*y+V*x+x*z+y*z+y+z=(x*z+y*z+y+z+x*y*U)+x*V:=by ring
    rw [K];ring
  simp_rw [e];rw [integral_const_mul,basic (by unfold P;positivity) hx b.ht (by linarith [b.hd,b.sum_lt,b.hs])]
  unfold afterV;ring
private lemma integrate_U (b:Strip) {x y z:ℝ} (hx:0<x) (hy:0<y) (hz:0<z) :
    (∫ U,afterV b x y z U ∂rayMeasure)=mC b*x^(-b.t)*(x*y)^(-b.s)*(P x y z)^(-(b.k+b.d)) := by
  unfold afterV;rw [integral_const_mul,show -(2*b.d-b.t)= -(b.s+(b.k+b.d)) by unfold Strip.k;ring,
    basic (by unfold P;positivity) (mul_pos hx hy) b.hs (add_pos b.hk b.hd)];unfold mC;ring

theorem pairMoment (b:Strip) {x y z:ℝ} (hx:0<x) (hy:0<y) (hz:0<z) :
    (∫ uv,moment b x y z uv.1 uv.2 ∂pairs)=mC b*x^(-b.t)*(x*y)^(-b.s)*(P x y z)^(-(b.k+b.d)) := by
  apply pair_eval (G:=afterV b x y z)
  · unfold Function.uncurry moment Q;fun_prop
  · intro U hU V hV;unfold moment Q;positivity
  · intro U hU;exact integrate_V b hx hy hz hU
  · intro U hU;unfold afterV P;have hB := beta_pos b.ht (show 0<2*b.d-b.t by linarith [b.sum_lt,b.hs,b.hd]);positivity
  · exact integrate_U b hx hy hz
  · have C:=mC_pos b;unfold P;positivity

theorem weighted_moment (b:Strip) {a:Shape} (ha:a∈cone) :
    (∫ uv,uv.1^(b.s-1)*uv.2^(b.t-1)*shape b.d uv.1 uv.2 a ∂pairs)=mC b*residual b a.2.2 a.1 a.2.1 := by
  let x:=a.2.2;let y:=a.1;let z:=a.2.1
  have hx : 0<x:=ha.2.2;have hy : 0<y:=ha.1;have hz : 0<z:=ha.2.1
  have e (uv:Pair) : uv.1^(b.s-1)*uv.2^(b.t-1)*shape b.d uv.1 uv.2 a=
      (x^(b.d-1)*y^(b.d-1)*z^(b.d-1))*moment b x y z uv.1 uv.2 := by unfold shape moment x y z;ring
  simp_rw [e];rw [integral_const_mul,pairMoment b hx hy hz,mul_rpow hx.le hy.le]
  have ex : x^(b.d-1)*x^(-b.t)*x^(-b.s)=x^(b.k-1) := by rw [←rpow_add hx,←rpow_add hx];congr 1;unfold Strip.k;ring
  have ey : y^(b.d-1)*y^(-b.s)=y^(b.d-b.s-1) := by rw [←rpow_add hy];congr 1;ring
  change _ = mC b*residual b x y z;rw [residual,←ex,←ey];ring

end AdS5CFT4.Protected.Witten.Contact.Four.Mellin
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.Mellin.weighted_moment
