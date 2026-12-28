import AdS5CFT4.Protected.EqualScalarExchangePosition
import AdS5CFT4.Protected.UnequalMixedTransform
/-! True absolutely convergent real Mellin transform of the finite
regular scalar exchange, at arbitrary allowed equal-pair degrees.
The same physical gamma measure is restored at each recursion
by the actual +1 ab shift; no inferred pole formula or contour
continuation. The open strip is precisely x,y>0, x+y<min(s,r). -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
open Real Witten Witten.Contact MeasureTheory Filter Four.Mellin
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open scoped Topology

structure Strip where
 sCharge:ℕ
 rCharge:ℕ
 hs:0<sCharge
 hr:2≤rCharge
 x:ℝ
 y:ℝ
 hx:0<x
 hy:0<y
 hS:x+y<(sCharge:ℝ)
 hR:x+y<(rCharge:ℝ)

def atDegree(q:Strip)(d:ℕ):RealStrip where
 w:=weights (q.sCharge+d) q.rCharge (by have H:=q.hs;omega) q.hr
 s:=q.x
 t:=q.y
 hs:=q.hx
 ht:=q.hy
 hk:=by dsimp [weights];linarith [q.hR]
 hh:=by dsimp [Weights.D,weights];push_cast;linarith [q.hS,show 0≤(d:ℝ) by positivity]
 hj:=by dsimp [Weights.D,weights];linarith [q.hy]
 hl:=by dsimp [Weights.D,weights];linarith [q.hx]

def abSlot(q:Strip)(d:ℕ):ℝ:=((q.sCharge+d:ℕ):ℝ)-q.x-q.y
lemma ab_slot(q:Strip)(d:ℕ):delta (atDegree q d) .ab=abSlot q d:=by
 unfold delta RealStrip.h atDegree abSlot Weights.D weights
 dsimp;ring
lemma ab_pos(q:Strip)(d:ℕ):0<abSlot q d:=by
 unfold abSlot
 push_cast
 linarith [q.hS,show 0≤(d:ℝ) by positivity]

lemma realstrip_eq(a b:RealStrip)(W:a.w=b.w)(S:a.s=b.s)(T:a.t=b.t):a=b:=by
 cases a;cases b;simp_all
lemma rise_degree(q:Strip)(d:ℕ):rise (atDegree q d) .ab=atDegree q (d+1):=by
 apply realstrip_eq
 · change raised (weights (q.sCharge+d) q.rCharge (by have H:=q.hs;omega) q.hr) .ab=_
   rw [weight_raise]
   rfl
 · simp [rise,riseS,atDegree,Edge.mark]
 · simp [rise,riseT,atDegree,Edge.mark]
lemma gamma_step(q:Strip)(d:ℕ):
 gammaSix (atDegree q (d+1))=gammaSix (atDegree q d)*abSlot q d:=by
 rw [←rise_degree,actual_gamma_raised,ab_slot]

def bare(q:Strip):ℕ→ℝ
 | 0=>mellinConstant (atDegree q 0).w/(4*(q.sCharge:ℝ)^2*abSlot q 0)
 | d+1=>(mellinConstant (atDegree q (d+1)).w+(massSq (q.sCharge+d+1)-massSq q.sCharge)*bare q d)/
   (4*((q.sCharge+d+1:ℕ):ℝ)^2*abSlot q (d+1))

theorem actual_contact_transform(q:Strip)(d:ℕ):
 let f:=Mixed.weighted (atDegree q 0) (contactProfile (q.sCharge+d) q.rCharge (by have H:=q.hs;omega) q.hr)
 Integrable f Four.pairs∧(∫uv,f uv ∂Four.pairs)=gammaSix (atDegree q d)*mellinConstant (atDegree q d).w:=by
 dsimp only
 let b:=atDegree q d
 have E:Mixed.weighted (atDegree q 0) (contactProfile (q.sCharge+d) q.rCharge (by have H:=q.hs;omega) q.hr)=
   fun uv=>amplitudeScale b.w*Mixed.weighted b (Four.Unequal.profile b.w) uv:=by
   funext uv
   unfold contactProfile Mixed.weighted b atDegree
   dsimp only
   ring
 rw [E]
 constructor
 · exact (Mixed.weighted_profile_L1 b).const_mul _
 · rw [integral_const_mul]
   change amplitudeScale b.w*transform b=_
   rw [actual_unequal_mellin_coefficient]
   ring

theorem actual_mellin_transform(q:Strip)(d:ℕ):
 let f:=Mixed.weighted (atDegree q 0) (positionProfile q.sCharge q.rCharge q.hs q.hr d)
 Integrable f Four.pairs∧(∫uv,f uv ∂Four.pairs)=gammaSix (atDegree q (d+1))*bare q d:=by
 dsimp only
 induction d with
 | zero=>
   have H:=actual_contact_transform q 0
   have H1:Integrable (Mixed.weighted (atDegree q 0) (contactProfile q.sCharge q.rCharge q.hs q.hr)) Four.pairs:=H.1
   have H2:(∫uv,Mixed.weighted (atDegree q 0) (contactProfile q.sCharge q.rCharge q.hs q.hr) uv ∂Four.pairs)=_:=H.2
   have E:Mixed.weighted (atDegree q 0) (positionProfile q.sCharge q.rCharge q.hs q.hr 0)=
     fun uv=>(4*(q.sCharge:ℝ)^2)⁻¹*Mixed.weighted (atDegree q 0) (contactProfile q.sCharge q.rCharge q.hs q.hr) uv:=by
     funext uv;unfold positionProfile Mixed.weighted;ring
   rw [E]
   refine ⟨H1.const_mul _,?_⟩
   rw [integral_const_mul,H2,gamma_step]
   simp only [bare]
   field_simp [(ab_pos q 0).ne',show (q.sCharge:ℝ)≠0 by exact_mod_cast q.hs.ne']
   
 | succ d ih=>
   let j:=q.sCharge+d+1
   let A:=Mixed.weighted (atDegree q 0) (contactProfile j q.rCharge (by unfold j;omega) q.hr)
   let B:=Mixed.weighted (atDegree q 0) (positionProfile q.sCharge q.rCharge q.hs q.hr d)
   let g:=massSq j-massSq q.sCharge
   have H1:Integrable A Four.pairs:=(actual_contact_transform q (d+1)).1
   have H2:(∫uv,A uv ∂Four.pairs)=gammaSix (atDegree q (d+1))*mellinConstant (atDegree q (d+1)).w:=(actual_contact_transform q (d+1)).2
   have J1:Integrable B Four.pairs:=ih.1
   have J2:(∫uv,B uv ∂Four.pairs)=gammaSix (atDegree q (d+1))*bare q d:=ih.2
   have E:Mixed.weighted (atDegree q 0) (positionProfile q.sCharge q.rCharge q.hs q.hr (d+1))=
      fun uv=>(4*(j:ℝ)^2)⁻¹*(A uv+g*B uv):=by
     funext uv;unfold A B j g Mixed.weighted;simp only [positionProfile];ring
   rw [E]
   refine ⟨(H1.add (J1.const_mul _)).const_mul _,?_⟩
   rw [integral_const_mul,integral_add H1 (J1.const_mul _),integral_const_mul,H2,J2,gamma_step q (d+1)]
   simp only [bare]
   unfold j g
   field_simp [(ab_pos q (d+1)).ne',show ((q.sCharge+d+1:ℕ):ℝ)≠0 by positivity]
   ring

#print axioms actual_contact_transform
#print axioms actual_mellin_transform
end AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
