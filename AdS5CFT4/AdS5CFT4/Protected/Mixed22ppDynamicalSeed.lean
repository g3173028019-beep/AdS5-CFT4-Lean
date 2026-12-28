import AdS5CFT4.Protected.MixedEqualPairSpinDensity
import AdS5CFT4.Protected.UnequalMixedTransform
import AdS5CFT4.SUSY.MixedWardMellin

/-! The reduced 22pp Ward seed itself has a genuine positive
D-function realization (up to its physical overall minus sign).
In our actual positive projective chart U=1/u, V=v/u, use D with
weights (2,2,p+2,p), and multiply its reduced profile by U/V.
The six Ward terms therefore have separately shifted real strips.
This does NOT identify their sum with the original tree in position
space; an additional protected rational term/contour calculation
would be needed for that stronger statement. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Dynamical
open Real MeasureTheory Set Filter Mellin
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.SUSY.MixedWardMellin (seed)

def w(n:ℕ):Weights:=raised (raised (Pair22.wN n) .bc) .ac
lemma weights(n:ℕ): (w n).a=2 ∧ (w n).b=2 ∧ (w n).c=(n:ℝ)+4 ∧ (w n).e=(n:ℝ)+2:=by
 unfold w Pair22.wN Pair22.lowered raised Edge.incA Edge.incB Edge.incC Edge.incE
 simp [Witten.Graviton.MixedTensor.pval] <;>norm_num <;>ring

lemma weight_D(n:ℕ):(w n).D=(n:ℝ)+5:=by
 obtain ⟨A,B,C,E⟩:=weights n
 unfold Weights.D;rw [A,B,C,E];ring

theorem actual_seed_contact(n:ℕ){a b c e:E4}(h:separated a b c e):
 let s:=orderedSix h
 Integrable (density (w n) a b c e) (halfSpace 4) ∧
 Dfun (w n) a b c e=amplitudeScale (w n)*externalScale (w n) s*profile (w n) s.crossU s.crossV:=by
 have L:=Pair22.lowered_L1 (p:=Witten.Graviton.MixedTensor.pval n) (by unfold Witten.Graviton.MixedTensor.pval;linarith [Nat.cast_nonneg (α:=ℝ) n]) h
 have L1:=actual_raised_L1 (Pair22.wN n) .bc h L
 have L2:=actual_raised_L1 (raised (Pair22.wN n) .bc) .ac h L1
 exact ⟨L2,actual_unequal_profile _ h L2⟩

structure SeedStrip where
 n:ℕ
 a:ℝ
 c:ℝ
 d:ℝ
 sum:a+c+d=2
 ha:1<a
 hc:-1<c
 hd:1<d
namespace SeedStrip
def b(q:SeedStrip):ℝ:=q.a+(q.n:ℝ)
lemma bpos(q:SeedStrip):0<q.b:=by unfold b;linarith [q.ha,Nat.cast_nonneg (α:=ℝ) q.n]
def strip(q:SeedStrip):RealStrip where
 w:=Dynamical.w q.n
 s:=q.c+1
 t:=q.d-1
 hs:=by linarith [q.hc]
 ht:=by linarith [q.hd]
 hk:=by rw [(weights q.n).2.2.2];linarith [q.ha,q.sum,Nat.cast_nonneg (α:=ℝ) q.n]
 hh:=by rw [weight_D,(weights q.n).2.2.1];linarith [q.ha,q.sum]
 hj:=by rw [(weights q.n).2.1,(weights q.n).2.2.1,weight_D];linarith [q.hd]
 hl:=by rw [weight_D,(weights q.n).2.2.2,(weights q.n).2.1];linarith [q.hc]

lemma actual_slots(q:SeedStrip):
 delta q.strip .ab=q.a-1 ∧ delta q.strip .ac=q.c+2 ∧
 delta q.strip .ae=q.d-1 ∧ delta q.strip .bc=q.d ∧
 delta q.strip .be=q.c+1 ∧ delta q.strip .ce=q.b:=by
 unfold delta RealStrip.h RealStrip.j RealStrip.l RealStrip.k b
 simp only [strip,weight_D,(weights q.n).2.1,(weights q.n).2.2.1,(weights q.n).2.2.2]
 exact ⟨by linarith [q.sum],by ring,trivial,by ring,trivial,by linarith [q.sum]⟩

def shiftedGamma(q:SeedStrip):ℝ:=Gamma q.a*Gamma q.b*Gamma q.d^2*Gamma (q.c+2)^2
lemma seed_gamma(q:SeedStrip):
 -gammaSix q.strip=shiftedGamma q*seed q.a q.d q.c:=by
 obtain ⟨A,C,D,J,S,B⟩:=q.actual_slots
 change q.strip.h=q.a-1 at A
 change q.strip.l=q.c+2 at C
 change q.strip.t=q.d-1 at D
 change q.strip.j=q.d at J
 change q.strip.s=q.c+1 at S
 change q.strip.k=q.b at B
 unfold gammaSix shiftedGamma seed
 rw [A,C,D,J,S,B]
 have ga:Gamma q.a=(q.a-1)*Gamma (q.a-1):=by
  simpa only [sub_add_cancel] using Gamma_add_one (show q.a-1≠0 by linarith [q.ha])
 have gd:Gamma q.d=(q.d-1)*Gamma (q.d-1):=by
  simpa only [sub_add_cancel] using Gamma_add_one (show q.d-1≠0 by linarith [q.hd])
 have gc:Gamma (q.c+2)=(q.c+1)*Gamma (q.c+1):=by
  simpa only [show q.c+1+1=q.c+2 by ring] using Gamma_add_one (show q.c+1≠0 by linarith [q.hc])
 rw [ga,gd,gc]
 rw [show (1-q.a)*(1-q.d)*(-1-q.c) = -((q.a-1)*(q.d-1)*(q.c+1)) by ring]
 field_simp [show q.a-1≠0 by linarith [q.ha],show q.d-1≠0 by linarith [q.hd],show q.c+1≠0 by linarith [q.hc]]
 <;>ring
end SeedStrip

def kernel(n:ℕ)(U V:ℝ):ℝ:=
 -(U/V)*(amplitudeScale (w n)/mellinConstant (w n))*profile (w n) U V

lemma mpos(n:ℕ) : 0 < mellinConstant (w n):=by
 unfold mellinConstant
 exact div_pos (mul_pos (sq_pos_of_pos pi_pos) (Gamma_pos_of_pos (by linarith [(w n).hD])))
   (mul_pos (by norm_num) (w n).gammaNorm_pos)

def sourceWeighted(n:ℕ)(c d:ℝ)(f:ℝ→ℝ→ℝ)(uv:Pair):ℝ:=uv.1^(c-1)*uv.2^(d-1)*f uv.1 uv.2

theorem actual_seed_transform(q:SeedStrip):
 Integrable (sourceWeighted q.n q.c q.d (kernel q.n)) pairs ∧
 (∫uv,sourceWeighted q.n q.c q.d (kernel q.n) uv ∂pairs)=
 q.shiftedGamma*seed q.a q.d q.c:=by
 let A:=amplitudeScale (w q.n)/mellinConstant (w q.n)
 have E:∀ᵐuv:Pair ∂pairs,sourceWeighted q.n q.c q.d (kernel q.n) uv=
  -A*Mixed.weighted q.strip (profile (w q.n)) uv:=by
  filter_upwards [uvPositive] with uv P
  obtain ⟨hU,hV⟩:=P
  unfold sourceWeighted kernel Mixed.weighted
  change uv.1^(q.c-1)*uv.2^(q.d-1)*(-(uv.1/uv.2)*A*profile (w q.n) uv.1 uv.2)=
    -A*(uv.1^(q.c+1-1)*uv.2^(q.d-1-1)*profile (w q.n) uv.1 uv.2)
  rw [show q.c+1-1=q.c by ring,show q.d-1-1=q.d-2 by ring]
  have X:uv.1^(q.c-1)*uv.1=uv.1^q.c:=by rw [←rpow_add_one hU.ne'];congr 1;ring
  have Y:uv.2^(q.d-1)/uv.2=uv.2^(q.d-2):=by
   rw [div_eq_mul_inv,←rpow_neg_one uv.2,←rpow_add hV];congr 1;ring
  rw [←X,←Y];ring
 constructor
 · exact ((Mixed.weighted_profile_L1 q.strip).const_mul (-A)).congr (E.mono fun _ h=>h.symm)
 · rw [integral_congr_ae E,integral_const_mul]
   change -A*transform q.strip=_
   unfold A
   have H:=actual_unequal_mellin_coefficient q.strip
   change amplitudeScale (w q.n)*transform q.strip=mellinConstant (w q.n)*gammaSix q.strip at H
   calc _= -(amplitudeScale (w q.n)*transform q.strip)/mellinConstant (w q.n):=by ring
        _= -gammaSix q.strip:=by rw [H];field_simp [(mpos q.n).ne']
        _=_:=q.seed_gamma

def witness(n:ℕ):SeedStrip:=⟨n,5/4,-1/2,5/4,by norm_num,by norm_num,by norm_num,by norm_num⟩
#print axioms actual_seed_contact
#print axioms SeedStrip.seed_gamma
#print axioms actual_seed_transform
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Dynamical
