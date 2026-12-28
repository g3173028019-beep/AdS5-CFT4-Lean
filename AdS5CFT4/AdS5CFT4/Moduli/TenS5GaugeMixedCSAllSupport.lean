import AdS5CFT4.Moduli.TenS5GaugeMixedCSStress
noncomputable section
namespace AdS5CFT4.Moduli.GaugeMixedCSAllSupport
open Finset ChiralUniversalMixedHodge
open GaugeMixedCSStress (extShuffle extStar)
open scoped BigOperators
abbrev P:=Fin 10
def pairAt(p:P):E5×E5:=![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)] p
def fs(p:P):Finset E5:={(pairAt p).1,(pairAt p).2}
def es(p:P):Finset E5:=univ\fs p
def eSign(p:P):ℤ:= -extStar (fs p)
def mSign(p:P):ℤ:=eSign p*extStar (es p)
lemma actual_mSign(p:P):mSign p=1:=by exact (show ∀p:P,mSign p=1 by decide) p
/-- Actual electric–magnetic exterior overlap: after erasing external
μ and internal m, only matching two exterior legs can contribute.
The Lorentz sign includes time in the common two-leg set, if present. -/
def w(μ:E5)(p q:P):ℤ:=if μ∈es p∧(es p).erase μ=fs q then
 eSign p*mSign q*(-1)^((es p).filter fun i=>i<μ).card*(if (0:E5)∈fs q then -1 else 1) else 0
/-- Literal exterior Hodge of two 2-forms: shuffle the two pairs to
ordered four-form, then take the Lorentzian Hodge of that four-form. -/
def csSign(μ:E5)(p q:P):ℤ:=if Disjoint (fs p) (fs q)∧univ\(fs p∪fs q)={μ} then
 extShuffle (fs p) (fs q)*extStar (fs p∪fs q) else 0
lemma actual_ext_weight(μ:E5)(p q:P):w μ p q= -csSign μ p q:=by
 exact (show ∀μ p q,w μ p q= -csSign μ p q by decide) μ p q
def aa(μ:E5):P:=![4,1,0,0,0] μ
def ab(μ:E5):P:=![9,9,9,8,7] μ
def ba(μ:E5):P:=![5,2,2,1,1] μ
def bb(μ:E5):P:=![8,8,6,6,5] μ
def ca(μ:E5):P:=![6,3,3,3,2] μ
def cb(μ:E5):P:=![7,7,5,4,4] μ
def sgn(μ:E5):ℤ:=![1,1,-1,1,-1] μ
def mask(a b p q:P):ℤ:=(if p=a then if q=b then 1 else 0 else 0)+(if p=b then if q=a then 1 else 0 else 0)
lemma actual_mask(μ:E5)(p q:P):csSign μ p q=sgn μ*(mask (aa μ) (ab μ) p q-mask (ba μ) (bb μ) p q+mask (ca μ) (cb μ) p q):=by
 exact (show ∀μ p q,csSign μ p q=sgn μ*(mask (aa μ) (ab μ) p q-mask (ba μ) (bb μ) p q+mask (ca μ) (cb μ) p q) by decide) μ p q
lemma actual_mask_sum(a b:P)(f:P→P→ℝ)(sym:∀p q,f p q=f q p):
 (∑p:P,∑q:P,(mask a b p q:ℝ)*f p q)=2*f a b:=by
 have E(p q:P):(mask a b p q:ℝ)*f p q=
   (if p=a then if q=b then f p q else 0 else 0)+(if p=b then if q=a then f p q else 0 else 0):=by
   unfold mask;split_ifs <;>norm_num <;>ring
 simp_rw [E,sum_add_distrib]
 have S(c d:P):(∑p:P,∑q:P,if p=c then if q=d then f p q else 0 else 0)=f c d:=by
   calc _=∑p:P,if p=c then f p d else 0:=by apply sum_congr rfl;intro p _;by_cases h:p=c <;>simp [h]
        _=_:=by simp
 rw [S,S,sym b a];ring
def triple(μ:E5)(f:P→P→ℝ):ℝ:=(sgn μ:ℝ)*(f (aa μ) (ab μ)-f (ba μ) (bb μ)+f (ca μ) (cb μ))
theorem actual_CS_sum(μ:E5)(f:P→P→ℝ)(sym:∀p q,f p q=f q p):
 (∑p:P,∑q:P,(csSign μ p q:ℝ)*f p q)=2*triple μ f:=by
 have E(p q:P):(csSign μ p q:ℝ)*f p q=(sgn μ:ℝ)*((mask (aa μ) (ab μ) p q:ℝ)*f p q-(mask (ba μ) (bb μ) p q:ℝ)*f p q+(mask (ca μ) (cb μ) p q:ℝ)*f p q):=by rw [actual_mask];push_cast;ring
 calc
   _=(sgn μ:ℝ)*((∑p:P,∑q:P,(mask (aa μ) (ab μ) p q:ℝ)*f p q)-(∑p:P,∑q:P,(mask (ba μ) (bb μ) p q:ℝ)*f p q)+(∑p:P,∑q:P,(mask (ca μ) (cb μ) p q:ℝ)*f p q)):=by
      simp only [E,mul_sum,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
   _=_:=by rw [actual_mask_sum _ _ f sym,actual_mask_sum _ _ f sym,actual_mask_sum _ _ f sym];unfold triple;ring
/-- All 15 gauge algebra matrices can enter every external pair. True
4!/96 and ordered exterior pair sum; actual extWeight above. -/
def allStress(k:ℝ)(U:P→Two)(μ m:E5):ℝ:=k^2/4*(∑p:P,∑q:P,(w μ p q:ℝ)*contractStar (U q) (U p) m)
lemma actual_stress_sum(k:ℝ)(U:P→Two)(μ m:E5):
 allStress k U μ m=(1/2)*(∑p:P,∑q:P,(csSign μ p q:ℝ)*GaugeMixedCSStress.rawStress k (U p) (U q) m):=by
 unfold allStress
 simp_rw [actual_ext_weight,Int.cast_neg,←actual_star_wedge,GaugeMixedCSStress.actual_cross_stress]
 simp_rw [mul_sum]
 apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _
 rw [GaugeMixedCSStress.actual_wedge_comm (U q) (U p) m];ring
#print axioms actual_mSign
#print axioms actual_ext_weight
#print axioms actual_mask
#print axioms actual_mask_sum
#print axioms actual_CS_sum
#print axioms actual_stress_sum
end AdS5CFT4.Moduli.GaugeMixedCSAllSupport
