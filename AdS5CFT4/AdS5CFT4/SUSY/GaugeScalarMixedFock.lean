import AdS5CFT4.SUSY.SL21FiniteOneOdd
/-! Actual finite-color mixed F^+ Z and two distinct odd
gaugino pair states. Reuse two independent even coordinate
families and exterior CAR for two independent odd families,
now allowing degree two odd. No commuting polynomial stand-in
for two odd letters. Two-annihilator vacuum readouts are the
actual ordered coefficients on this selected length-two domain. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.GaugeScalarMixed
open SL2Finite (Poly Coord Ix Mat)
open SL21Finite (Ext Vec χ car)
set_option backward.isDefEq.respectTransparency false
def aug{N:ℕ}:Ext N→ₐ[Poly 2 N]Poly 2 N:=ExteriorAlgebra.algebraMapInv
def vacRead{N:ℕ}(F:Ext N):ℂ:=MvPolynomial.eval (fun _:Coord 2 N=>0) (aug F)
def evLetter{N:ℕ}(p:Coord 2 N):Ext N:=algebraMap (Poly 2 N) (Ext N) (X p)
def evPair{N:ℕ}(p q:Coord 2 N):Ext N:=evLetter p*evLetter q
def odPair{N:ℕ}(p q:Coord 2 N):Ext N:=χ p*χ q
def δm{N:ℕ}(p q:Coord 2 N):ℂ:=if p=q then 1 else 0
lemma aug_even{N:ℕ}(p:Coord 2 N):aug (evLetter p)=X p:=by
 exact ExteriorAlgebra.algebraMap_leftInverse (Vec N) _
lemma aug_odd{N:ℕ}(p:Coord 2 N):aug (χ p)=0:=by
 simp [aug,ExteriorAlgebra.algebraMapInv,χ]
lemma actual_car_mul{N:ℕ}(p q:Coord 2 N)(F:Ext N):
 car p (χ q*F)=δm p q • F-χ q*car p F:=by
 unfold car χ
 rw [CliffordAlgebra.contractLeft_ι_mul]
 by_cases H:p=q
 · subst q;simp [δm,Pi.single_apply,Algebra.smul_def]
 · simp [δm,H,Pi.single_apply,eq_comm]
lemma car_one{N:ℕ}(p:Coord 2 N):car p (1:Ext N)=0:=by unfold car;simp only [CliffordAlgebra.contractLeft_one]
lemma car_scalar{N:ℕ}(p:Coord 2 N)(c:Poly 2 N):car p (algebraMap (Poly 2 N) (Ext N) c)=0:=by
 have E:algebraMap (Poly 2 N) (Ext N) c=c • (1:Ext N):=by rw [Algebra.smul_def,mul_one]
 rw [E,map_smul,car_one,smul_zero]
lemma car_odd{N:ℕ}(p q:Coord 2 N):car p (χ q)=δm p q • (1:Ext N):=by
 simpa [car_one] using actual_car_mul p q (1:Ext N)
def readB{N:ℕ}(p q:Coord 2 N)(F:Ext N):ℂ:=
 MvPolynomial.eval (fun _=>0) (pderiv q (pderiv p (aug F)))
def readO{N:ℕ}(p q:Coord 2 N)(F:Ext N):ℂ:=vacRead (car q (car p F))
lemma readB_add{N:ℕ}(p q:Coord 2 N)(F G:Ext N):
 readB p q (F+G)=readB p q F+readB p q G:=by simp [readB,map_add]
lemma readO_add{N:ℕ}(p q:Coord 2 N)(F G:Ext N):
 readO p q (F+G)=readO p q F+readO p q G:=by simp [readO,vacRead,map_add]
lemma aug_smul{N:ℕ}(r:ℂ)(F:Ext N):aug (r • F)=r • aug F:=by
 exact (aug (N:=N)).toLinearMap.map_smul_of_tower r F
lemma car_csmul{N:ℕ}(p:Coord 2 N)(r:ℂ)(F:Ext N):car p (r • F)=r • car p F:=by
 exact (car p).map_smul_of_tower r F
lemma readB_scale{N:ℕ}(p q:Coord 2 N)(r:ℂ)(F:Ext N):
 readB p q (r • F)=r*readB p q F:=by
 simp only [readB,aug_smul,MvPolynomial.smul_eq_C_mul,pderiv_C_mul,map_mul,MvPolynomial.eval_C]
lemma readO_scale{N:ℕ}(p q:Coord 2 N)(r:ℂ)(F:Ext N):
 readO p q (r • F)=r*readO p q F:=by
 simp only [readO,vacRead,car_csmul,aug_smul,MvPolynomial.smul_eval]
lemma readB_finSum{N:ℕ}{I:Type*}(s:Finset I)(f:I→Ext N)(p q:Coord 2 N):
 readB p q (∑i∈s,f i)=∑i∈s,readB p q (f i):=by simp [readB,map_sum]
lemma readO_finSum{N:ℕ}{I:Type*}(s:Finset I)(f:I→Ext N)(p q:Coord 2 N):
 readO p q (∑i∈s,f i)=∑i∈s,readO p q (f i):=by simp [readO,vacRead,map_sum]
lemma single_deriv{N:ℕ}(p r:Coord 2 N):pderiv p (X r:Poly 2 N)=C (δm p r):=by
 by_cases H:p=r<;>simp [H,pderiv_X,Pi.single_apply,δm,eq_comm]
lemma readB_even{N:ℕ}(p q r s:Coord 2 N):
 readB p q (evPair r s)=δm p r*δm q s+δm p s*δm q r:=by
 unfold evPair readB
 rw [map_mul,aug_even,aug_even,pderiv_mul,single_deriv,single_deriv,map_add,pderiv_C_mul,mul_comm (X r) (C (δm p s)),pderiv_C_mul,single_deriv,single_deriv]
 simp only [map_add,map_mul,MvPolynomial.eval_C]
lemma readB_odd{N:ℕ}(p q r s:Coord 2 N):readB p q (odPair r s)=0:=by simp [odPair,readB,aug_odd]
lemma readO_even{N:ℕ}(p q r s:Coord 2 N):readO p q (evPair r s)=0:=by
 have H:evPair r s=algebraMap (Poly 2 N) (Ext N) (X r*X s):=by rw [map_mul];rfl
 rw [H,readO,car_scalar,map_zero,vacRead,map_zero,map_zero]
lemma readO_odd{N:ℕ}(p q r s:Coord 2 N):
 readO p q (odPair r s)=δm p r*δm q s-δm p s*δm q r:=by
 unfold odPair readO
 rw [actual_car_mul,car_odd p s,map_sub,car_csmul,car_odd q s,mul_smul_comm,car_csmul]
 simp only [mul_one,car_odd,smul_smul,vacRead,map_sub,aug_smul,map_one,MvPolynomial.smul_eval,mul_one]
#print axioms readB_even
#print axioms readO_odd
end AdS5CFT4.SUSY.GaugeScalarMixed
