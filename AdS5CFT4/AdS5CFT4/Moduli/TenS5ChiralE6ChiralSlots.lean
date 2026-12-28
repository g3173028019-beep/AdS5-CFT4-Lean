import AdS5CFT4.Moduli.TenS5ChiralE6GaugeSlots
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Finset ChiralTTGeometry
open scoped BigOperators
def mixed(g:Pair15):Bool:=decide (aOf g<3∧3≤bOf g)
def missLow(g:Pair15):Axis:=⟨(3-(aOf g).val-(bOf g).val)%6,Nat.mod_lt _ (by decide)⟩
def missHigh(g:Pair15):Axis:=⟨(12-(aOf g).val-(bOf g).val)%6,Nat.mod_lt _ (by decide)⟩
def complementPair:Axis→Pair15:=![encPair 1 2,encPair 0 2,encPair 0 1,encPair 4 5,encPair 3 5,encPair 3 4]
def xPartner:Idx→Idx
 | .inl g=>if bOf g<3 then .inr (missLow g,1) else if 3≤aOf g then .inr (missHigh g,0) else .inl g
 | .inr k=>if (k.1<3∧k.2=1)∨(3≤k.1∧k.2=0) then .inl (complementPair k.1) else .inr k
def xSignV(i:Axis):ℤ:=if i=1∨i=3∨i=5 then -1 else 1
def xSign:Idx→ℤ
 | .inl g=>if bOf g<3 then xSignV (missLow g) else if 3≤aOf g then xSignV (missHigh g) else 0
 | .inr k=>if (k.1<3∧k.2=1)∨(3≤k.1∧k.2=0) then xSignV k.1 else 0
def xSupp(n:Idx):ℤ:=if xSign n=0 then 0 else 1
def xEntryZ(i j:Idx):ℤ:=if i=xPartner j then xSign j else 0
lemma cert_x_props:∀n:Idx,xPartner (xPartner n)=n∧xSign (xPartner n)=xSign n∧(xSign n)^2=xSupp n:=by decide
lemma cert_x_count:(∑n:Idx,xSupp n)=12:=by decide
lemma cert_x_gauge0:∀g k:Pair15,xEntryZ (.inl g) (.inl k)=0:=by decide
def epsZ(a b c i j k:Axis):ℤ:=deltaZ a i*(deltaZ b j*deltaZ c k-deltaZ b k*deltaZ c j)-deltaZ a j*(deltaZ b i*deltaZ c k-deltaZ b k*deltaZ c i)+deltaZ a k*(deltaZ b i*deltaZ c j-deltaZ b j*deltaZ c i)
lemma cert_x_cross:∀g:Pair15,∀k:Axis×Fin 2,xEntryZ (.inl g) (.inr k)=(if k.2=0 then -epsZ 3 4 5 k.1 (aOf g) (bOf g) else epsZ 0 1 2 k.1 (aOf g) (bOf g)):=by decide
lemma actual_delta_cast(i j:Axis):((deltaZ i j:ℤ):ℝ)=delta i j:=by by_cases h:i=j <;>simp [deltaZ,delta,h]
lemma actual_eps_cast(a b c i j k:Axis):((epsZ a b c i j k:ℤ):ℝ)=eps a b c i j k:=by simp [epsZ,eps,actual_delta_cast]
/-- BHS lower generator Rphys ordered ±F/√2. Ascending orthonormal
basis multiplies by √2, giving literal ±F. This cert binds both
complementary oriented triples rather than just count of support. -/
theorem actual_cross_read(g:Pair15)(k:Axis×Fin 2):((xEntryZ (.inl g) (.inr k):ℤ):ℝ)=(if k.2=0 then -eps 3 4 5 k.1 (aOf g) (bOf g) else eps 0 1 2 k.1 (aOf g) (bOf g)):=by
 have H:=congrArg (fun a:ℤ=>(a:ℝ)) (cert_x_cross g k)
 by_cases h:k.2=0 <;>simpa [h,actual_eps_cast] using H
/-- Mixed gauge pair: every active gauge transition hits putative
X support at exactly one endpoint, and the X K X path coefficient
is zero. Internal pair: genuine signed partner commutation and
anisotropic ratio invariance on X support. -/
theorem cert_mixed_path(g:Pair15):∀n:Idx,mixed g=true→xSign (jPartner g (xPartner n))*jSign g (xPartner n)*xSign n=0 ∧ (jSign g n≠0→xSupp n+xSupp (jPartner g n)=1):=by fin_cases g <;>decide
theorem cert_inside_path(g:Pair15):∀n:Idx,mixed g=false→jPartner g (xPartner n)=xPartner (jPartner g n) ∧ jSign g (xPartner n)*xSign n=xSign (jPartner g n)*jSign g n ∧ (xSign n≠0 → ratioSign g (xPartner n)=ratioSign g n):=by fin_cases g <;>decide
lemma cert_gauge_support(g:Pair15):xSupp (.inl g)=if mixed g then 0 else 1:=by fin_cases g <;>decide
def xLow(n:Idx):Bool:=match n with | .inl g=>decide (aOf g<3) | .inr k=>decide (k.1<3)
def xExpSign(n:Idx):ℤ:=if xSign n=0 then 0 else match n with | .inl _=>1 | .inr _=> -1
/-- Actual log-weight difference on X: entire triple log weight,
with opposite sign on reversed link and complementary half. -/
theorem cert_x_exp:∀n:Idx,∀i:Axis,exp27 n i-exp27 (xPartner n) i=xExpSign n*(if xLow n then (if i < 3 then 1 else 0) else (if 3 ≤ i then 1 else 0)):=by decide
#print axioms cert_x_props
#print axioms cert_x_count
#print axioms actual_cross_read
#print axioms cert_mixed_path
#print axioms cert_inside_path
#print axioms cert_gauge_support
#print axioms cert_x_exp
end AdS5CFT4.Moduli.ChiralE6
