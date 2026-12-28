import AdS5CFT4.SUSY.SingletonIndexOccupations
import AdS5CFT4.SUSY.IndexLetterTrace
/-! Actual SCI fugacity of each unpaired physical oscillator
occupation, using the independently measured oscillator R, spin
and energy labels. The derivative tower extracted from the actual
cohomology is not a postulated surviving-letter spectrum. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
open AdS5CFT4.SUSY.IndexQ
open AdS5CFT4.SUSY
def occMono(x y:ℂ)(u:Fin 3→ℂ)(t:Occupation):ℂ:=
 x^(jLeft2 t+jRight2 t)*y^(jLeft2 t-jRight2 t)*∏k,u k^(rCharge t k)
def stemMono(x y:ℂ)(u:Fin 3→ℂ)(s:Finset (Fin 4)):ℂ:=
 (x*y)^((2:ℤ)-s.card)*∏k,u k^(rCharge (0,s) k)
lemma param_lplus(s:Finset (Fin 4))(n m:ℕ)(hs:s.card≤n+m+2):
 jLeft2 (paramOcc s n m,s)+jRight2 (paramOcc s n m,s)=((2*n:ℕ):ℤ)+2-s.card:=by
 unfold jLeft2 jRight2
 simp [param_a0,param_a1,param_b0,param_b1,Int.ofNat_sub hs]
 omega
lemma param_lminus(s:Finset (Fin 4))(n m:ℕ)(hs:s.card≤n+m+2):
 jLeft2 (paramOcc s n m,s)-jRight2 (paramOcc s n m,s)=((2*m:ℕ):ℤ)+2-s.card:=by
 unfold jLeft2 jRight2
 simp [param_a0,param_a1,param_b0,param_b1,Int.ofNat_sub hs]
 omega
theorem actual_param_mono(x y:ℂ)(hx:x≠0)(hy:y≠0)(u:Fin 3→ℂ)
 (s:Finset (Fin 4))(n m:ℕ)(hs:s.card≤n+m+2):
 occMono x y u (paramOcc s n m,s)=(x^2)^n*(y^2)^m*stemMono x y u s:=by
 unfold occMono stemMono
 rw [param_lplus s n m hs,param_lminus s n m hs]
 rw [show ((2*n:ℕ):ℤ)+2-(s.card:ℤ)=((2*n:ℕ):ℤ)+(2-s.card) by ring,
     show ((2*m:ℕ):ℤ)+2-(s.card:ℤ)=((2*m:ℕ):ℤ)+(2-s.card) by ring,
     zpow_add₀ hx,zpow_add₀ hy,mul_zpow]
 simp only [zpow_natCast,pow_mul,rCharge,Prod.snd]
 ring
lemma stem_empty(x y:ℂ)(u:Fin 3→ℂ):stemMono x y u ∅=x^2*y^2:=by
 norm_num [stemMono,rCharge,mul_pow]
lemma stem_single(x y:ℂ)(u:Fin 3→ℂ)(n:∀i,u i≠0)(bal:u 0*u 1*u 2=x*y)(i:Fin 3):
 stemMono x y u {i.succ}=OneLetter.pair u i^2:=by
 have H:stemMono x y u {i.succ}=OneLetter.mono x y u (.leftW i.succ true):=by
  simp [stemMono,rCharge,OneLetter.mono,quantum,IndexQ.sgn]
 rw [H,OneLetter.spinor x y u n bal]
def fullExt:Finset (Fin 4):={1,2,3}
def twoExt(i:Fin 3):Finset (Fin 4):=fullExt.erase i.succ
lemma pair_r(i k:Fin 3):rCharge (0,twoExt i) k=(Pi.single i (2:ℤ):Fin 3→ℤ) k:=by
 fin_cases i <;>fin_cases k <;>decide
lemma twoExt_card(i:Fin 3):(twoExt i).card=2:=by fin_cases i <;>decide
lemma stem_pair(x y:ℂ)(u:Fin 3→ℂ)(i:Fin 3):stemMono x y u (twoExt i)=u i^2:=by
 have H:stemMono x y u (twoExt i)=OneLetter.mono x y u (.scalar i true):=by
  simp [stemMono,twoExt_card,pair_r,OneLetter.mono,quantum,IndexQ.sgn]
 rw [H,OneLetter.scalar]
lemma full_r(k:Fin 3):rCharge (0,fullExt) k=1:=by fin_cases k <;>decide
lemma stem_full(x y:ℂ)(hx:x≠0)(hy:y≠0)(u:Fin 3→ℂ)(bal:u 0*u 1*u 2=x*y):
 stemMono x y u fullExt=1:=by
 have H:fullExt.card=3:=by decide
 rw [stemMono,H]
 simp only [full_r,zpow_one,Fin.prod_univ_three]
 norm_num
 rw [bal]
 field_simp [hx,hy]
#print axioms actual_param_mono
#print axioms stem_empty
#print axioms stem_single
#print axioms stem_pair
#print axioms stem_full
end AdS5CFT4.SUSY.Singleton.IndexDifferential
