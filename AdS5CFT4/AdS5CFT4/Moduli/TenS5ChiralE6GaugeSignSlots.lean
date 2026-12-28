import AdS5CFT4.Moduli.TenS5ChiralE6GaugeHiggs
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset ChiralTTGeometry
open scoped Matrix BigOperators
abbrev SignChoice:=Fin 2×Fin 2×Fin 2×Fin 2
def signBit(a:Fin 2):ℤ:=if a=0 then 1 else -1
def signAxis(q:SignChoice):Axis→ℤ:=![signBit q.1,signBit q.2.1,signBit q.1*signBit q.2.1,signBit q.2.2.1,signBit q.2.2.2,signBit q.2.2.1*signBit q.2.2.2]
def signGauge(q:SignChoice)(g:Pair15):ℤ:=signAxis q (aOf g)*signAxis q (bOf g)
def sign27(q:SignChoice):Idx→ℤ|.inl g=>signGauge q g|.inr v=>signAxis q v.1
/-- Actual SO(3)×SO(3) diagonal sign rotations: each block det+1. -/
lemma cert_sign_frame:∀q:SignChoice,(signAxis q 0*signAxis q 1*signAxis q 2=1)∧(signAxis q 3*signAxis q 4*signAxis q 5=1)∧(∀i:Axis,(signAxis q i)^2=1):=by decide
lemma cert_sign27_square:∀q:SignChoice,∀n:Idx,(sign27 q n)^2=1:=by decide
lemma cert_sign_X:∀q:SignChoice,∀n:Idx,xSign n≠0→sign27 q (xPartner n)*sign27 q n=1:=by decide
lemma cert_sign_J(g:Pair15):∀q:SignChoice,∀n:Idx,jSign g n≠0→sign27 q (jPartner g n)*sign27 q n=signGauge q g:=by fin_cases g <;>decide
/-- Fifteen distinct nontrivial characters of the actual 16-element
physical subgroup; any two gauge generators have opposite character
for some same-background sign rotation. -/
lemma cert_sign_separate(g:Pair15):∀k:Pair15,g≠k→∃q:SignChoice,signGauge q g*signGauge q k= -1:=by fin_cases g <;>decide
#print axioms cert_sign_frame
#print axioms cert_sign_X
#print axioms cert_sign_J
#print axioms cert_sign_separate
end AdS5CFT4.Moduli.ChiralE6
