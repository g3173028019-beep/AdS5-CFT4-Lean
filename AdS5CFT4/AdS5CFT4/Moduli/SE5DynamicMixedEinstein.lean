import AdS5CFT4.Moduli.SE5DynamicTenTauEuler
import AdS5CFT4.Moduli.SE5DynamicF5Bianchi
import AdS5CFT4.Moduli.SE5DynamicF5SelfDual
noncomputable section
namespace AdS5CFT4.Moduli.SE5DynamicMixedEinstein
open Finset
open AdS5CFT4.Moduli.SE5DynamicTenTauContraction
open AdS5CFT4.Moduli.SE5DynamicF5Bianchi (J topW actual_J2 hm fm h0 f0 actual_hm actual_fm Zflux)
open AdS5CFT4.Moduli.SE5ChiralGaugeClosure (Two wedge4 s)
open AdS5CFT4.Moduli.SE5DynamicChiralMatter (Q)
open AdS5CFT4.Moduli.RomansSE5 (I e two omR omI three)
open scoped BigOperators
/-- Original 1003.5642v2 App.B.13 mix α–Reeb Ricci, converted from orthonormal
 gbar frame to η_A coordinate leg by exp(V). Original geometric connection
 formula is input. Actual warped density cancellation below. -/
lemma actual_mixed_density(h d f:ℝ)(hp:0<h):d/h^5*(h*(h^4*f))=d*f:=by field_simp [hp.ne'] <;>ring
lemma actual_mixed_density_deriv(h d f:ℝ→ℝ)(t:ℝ)(hp:∀x,0<h x):
 deriv (fun x=>d x/(h x)^5*(h x*((h x)^4*f x))) t=deriv (fun x=>d x*f x) t:=by
 congr 1;funext x;exact actual_mixed_density (h x) (d x) (f x) (hp x)
def originalRicci(h dF:ℝ):ℝ:= -1/(2*h^3)*(h^3*dF)
lemma actual_Ricci(h dF:ℝ)(hp:0<h):originalRicci h dF= -dF/2:=by unfold originalRicci;field_simp [hp.ne'] <;>ring
lemma actual_anchor(p:ℂ)(a b:I):angular3 p 4 a b=angular2 p a b:=by
 fin_cases a <;>fin_cases b <;>norm_num [angular3,three,angular2,omR,omI,two,e]
def cross3(w:ℝ)(A:ExtMode)(p:ℂ)(μ:E):ℝ:=∑j:Slot,∑k:Slot,invG w j*invG w k*G A p (.inl μ) j k*G A p (.inr 4) j k
lemma actual_raw_cross3(w:ℝ)(hw:0<w)(A:ExtMode)(p:ℂ)(μ:E):cross3 w A p μ=16/w^2*rePair (A μ) p:=by
 unfold cross3
 simp_rw [Fintype.sum_sum_type,invG,Sum.elim_inl,Sum.elim_inr,G]
 simp only [mul_zero,zero_mul,Finset.sum_const_zero,zero_add,add_zero]
 simp_rw [actual_anchor]
 change pair2 w (A μ) p=16/w^2*rePair (A μ) p
 rw [actual_angular2 w hw];ring
lemma actual_phase_pair(r u P b c:ℝ):rePair (hm r u P b c) (h0 r)+rePair (fm r u P b c) (f0 r)=6*r^2*Q P b:=by
 rw [actual_hm,actual_fm];simp [rePair,h0,f0,Q,Complex.mul_re,Complex.mul_im] <;>ring
def stress3(w r:ℝ)(u P b c:E→ℝ)(μ:E):ℝ:=(cross3 w (fun i=>hm r (u i) (P i) (b i) (c i)) (h0 r) μ+cross3 w (fun i=>fm r (u i) (P i) (b i) (c i)) (f0 r) μ)/4
lemma actual_stress3(w r:ℝ)(hw:0<w)(u P b c:E→ℝ)(μ:E):stress3 w r u P b c μ=24*r^2/w^2*Q (P μ) (b μ):=by
 unfold stress3;rw [actual_raw_cross3 w hw,actual_raw_cross3 w hw]
 have H:=actual_phase_pair r (u μ) (P μ) (b μ) (c μ)
 linear_combination (4/w^2)*H
def ep(a b c d e0:E):ℝ:=if a=b∨a=c∨a=d∨a=e0∨b=c∨b=d∨b=e0∨c=d∨c=e0∨d=e0 then 0 else
 (if b<a then -1 else 1)*(if c<a then -1 else 1)*(if d<a then -1 else 1)*(if e0<a then -1 else 1)*
 (if c<b then -1 else 1)*(if d<b then -1 else 1)*(if e0<b then -1 else 1)*
 (if d<c then -1 else 1)*(if e0<c then -1 else 1)*(if e0<d then -1 else 1)
def pairs:List (E×E):=[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def Star3(K:Two)(a b c:E):ℝ:=(pairs.map fun p=>ep p.1 p.2 a b c*eSign p.1*eSign p.2*K p.1 p.2).sum
def cPair(K:Two)(a:E):ℝ:=(pairs.map fun p=>eSign p.1*eSign p.2*Star3 K a p.1 p.2*K p.1 p.2).sum
def starCS(K:Two)(a:E):ℝ:=if a=0 then wedge4 K K 1 2 3 4 else if a=1 then wedge4 K K 0 2 3 4 else if a=2 then -wedge4 K K 0 1 3 4 else if a=3 then wedge4 K K 0 1 2 4 else -wedge4 K K 0 1 2 3
lemma actual_CS_cross(K:Two)(a:E):cPair K a=starCS K a:=by
 fin_cases a <;>norm_num [cPair,Star3,pairs,ep,eSign,starCS,wedge4] <;>ring
lemma actual_CS_neg(K:Two)(a:E):starCS (fun i j=> -K i j) a=starCS K a:=by
 fin_cases a <;>norm_num [starCS,wedge4] <;>ring
def Jnorm(w:ℝ):ℝ:=(∑i:I,∑j:I,invI w i*invI w j*(J i j)^2)/2
lemma actual_Jnorm(w:ℝ)(hw:0<w):Jnorm w=2/w^2:=by
 norm_num [Jnorm,J,invI,two,e,Fin.sum_univ_succ] <;>field_simp [hw.ne'] <;>ring
open AdS5CFT4.Moduli.SE5DynamicF5SelfDual (ASlot orient lor extSign)
set_option maxRecDepth 4000 in
lemma actual_ext4_sign:∀a:E,lor (({a}:ASlot)ᶜ)*orient ({a}:ASlot)*extSign (({a}:ASlot)ᶜ)= -1:=by decide
def ext4Pair(w k:ℝ)(a:E):ℝ:=w^4*((lor (({a}:ASlot)ᶜ):ℝ)*(orient ({a}:ASlot):ℝ)*(extSign (({a}:ASlot)ᶜ):ℝ))*k
lemma actual_ext4Pair(w k:ℝ)(a:E):ext4Pair w k a= -w^4*k:=by
 have H:((lor (({a}:ASlot)ᶜ):ℝ)*(orient ({a}:ASlot):ℝ)*(extSign (({a}:ASlot)ᶜ):ℝ))= -1:=by exact_mod_cast actual_ext4_sign a
 unfold ext4Pair;rw [H];ring
/-- Original F5 mixed stress only three matching supports after contractions. -/
def stress5(w Z k:ℝ)(K:Two)(a:E):ℝ:=((4*Z/w^4)*(-2/w^4)*ext4Pair w k a+2*Z*k*(topW J J)^2/w^4+w^2*Jnorm w*cPair K a)/4
lemma actual_stress5(w Z k:ℝ)(hw:0<w)(K:Two)(a:E):stress5 w Z k K a=4*Z/w^4*k+starCS K a/2:=by
 unfold stress5;rw [actual_ext4Pair,actual_J2,actual_Jnorm w hw,actual_CS_cross];field_simp [hw.ne'] <;>ring
theorem actual_mixed_Einstein(h w r dF:ℝ)(hp:0<h)(hw:0<w)(hs:0<s r)(H:w^2=s r)(F:Two)(u P b c:E→ℝ)(a:E):
 originalRicci h dF-stress3 w r u P b c a-stress5 w (Zflux r) (-4*r^2*Q (P a) (b a)) (fun i j=> -F i j) a= -(dF+starCS F a+16*r^2/(s r)^2*Q (P a) (b a))/2:=by
 rw [actual_Ricci h dF hp,actual_stress3 w r hw,actual_stress5 w (Zflux r) (-4*r^2*Q (P a) (b a)) hw,actual_CS_neg]
 rw [show w^4=(s r)^2 by rw [←H];ring,H]
 field_simp [hs.ne'];unfold s Zflux;ring
#print axioms actual_mixed_density_deriv
#print axioms actual_Ricci
#print axioms actual_raw_cross3
#print axioms actual_stress3
#print axioms actual_CS_cross
#print axioms actual_Jnorm
#print axioms actual_ext4Pair
#print axioms actual_stress5
#print axioms actual_mixed_Einstein
end AdS5CFT4.Moduli.SE5DynamicMixedEinstein
