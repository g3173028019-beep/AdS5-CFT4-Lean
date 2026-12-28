import AdS5CFT4.SUSY.SchurBRSTAnomaly
/-! Literal six-slot fermionic Wick pair and Kronecker delta reduction.
The four terms of the previous cubic ghost anomaly are here obtained
from full color contractions and actual alternating pairing signs.
No normal-order self-contraction is included inside a cubic current. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset
/-- Sign from pulling slot q adjacent to p, then removing those slots and
pulling the second pair together in the surviving order. -/
def removedBetween(p q r s:ℕ):ℕ:=(if r<p ∧ p<s then 1 else 0)+(if r<q ∧ q<s then 1 else 0)
def pairSign(p q r s:ℕ):ℝ:=(-1:ℝ)^((q-p-1)+(s-r-1-removedBetween p q r s))
theorem actual_fermion_signs:
 pairSign 0 5 2 3=1 ∧ pairSign 0 5 2 4= -1 ∧
 pairSign 1 5 2 3= -1 ∧ pairSign 1 5 2 4=1:=by norm_num [pairSign,removedBetween]
def lit1 {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):ℝ:=
 ∑a,∑c,∑f,∑d,∑e,∑b,
 if b=i then (if e=j then (if d=c then (if f=a then F a b c*F d e f else 0) else 0) else 0) else 0
def lit2 {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):ℝ:=
 ∑a,∑c,∑f,∑e,∑d,∑b,
 if b=i then (if d=j then (if e=c then (if f=a then F a b c*F d e f else 0) else 0) else 0) else 0
def lit3 {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):ℝ:=
 ∑b,∑c,∑f,∑d,∑e,∑a,
 if a=i then (if e=j then (if d=c then (if f=b then F a b c*F d e f else 0) else 0) else 0) else 0
def lit4 {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):ℝ:=
 ∑b,∑c,∑f,∑e,∑d,∑a,
 if a=i then (if d=j then (if e=c then (if f=b then F a b c*F d e f else 0) else 0) else 0) else 0
theorem actual_lit1 {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):lit1 F i j=ghost1 F i j:=by simp [lit1,ghost1]
theorem actual_lit2 {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(i j:Fin D): -lit2 F i j=ghost2 F i j:=by simp [lit2,ghost2]
theorem actual_lit3 {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(i j:Fin D): -lit3 F i j=ghost3 F i j:=by simp [lit3,ghost3]
theorem actual_lit4 {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):lit4 F i j=ghost4 F i j:=by simp [lit4,ghost4]
def literalCubic {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):ℝ:=
 (pairSign 0 5 2 3*lit1 F i j+pairSign 0 5 2 4*lit2 F i j+
  pairSign 1 5 2 3*lit3 F i j+pairSign 1 5 2 4*lit4 F i j)/4
theorem literal_read {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):
 literalCubic F i j=BRSTghostDouble F i j:=by
 unfold literalCubic BRSTghostDouble
 rw [actual_fermion_signs.1,actual_fermion_signs.2.1,actual_fermion_signs.2.2.1,actual_fermion_signs.2.2.2]
 rw [←actual_lit1,←actual_lit2,←actual_lit3,←actual_lit4];ring
theorem literal_central_cancel {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)
 (H:∀a b c,F a b c= -F b a c)(i j:Fin D):
 gaugeWick eps false (adMat F i) (adMat F j)+literalCubic F i j=0:=by
 rw [literal_read];exact quantum_central_anomaly F H i j
#print axioms actual_fermion_signs
#print axioms literal_read
#print axioms literal_central_cancel
end AdS5CFT4.SUSY.Schur
