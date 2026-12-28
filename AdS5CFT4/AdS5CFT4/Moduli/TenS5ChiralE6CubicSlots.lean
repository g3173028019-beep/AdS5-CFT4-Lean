import AdS5CFT4.Moduli.TenS5ChiralE6Boost
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open scoped Matrix BigOperators
def orderZ(a b:Axis):ℤ:=if a=b then 0 else if b<a then -1 else 1
def crossZ(g h:Pair15):ℤ:=orderZ (aOf g) (aOf h)*orderZ (aOf g) (bOf h)*orderZ (bOf g) (aOf h)*orderZ (bOf g) (bOf h)
def epsGaugeZ(g h k:Pair15):ℤ:=crossZ g h*crossZ g k*crossZ h k
/-- Literal six-index alternating sign: product of all pair order
signs, vanishes on a repeated axis and equals +1 for 0..5. -/
def epsSixZ(a b c d e f:Axis):ℤ:=orderZ a b*orderZ a c*orderZ a d*orderZ a e*orderZ a f*orderZ b c*orderZ b d*orderZ b e*orderZ b f*orderZ c d*orderZ c e*orderZ c f*orderZ d e*orderZ d f*orderZ e f
lemma actual_order_pair(g:Pair15):orderZ (aOf g) (bOf g)=1:=by have H: aOf g<bOf g:=(actual_pairs g).1;simp [orderZ,ne_of_lt H,not_lt_of_ge H.le]
lemma actual_epsGauge(g h k:Pair15):epsGaugeZ g h k=epsSixZ (aOf g) (bOf g) (aOf h) (bOf h) (aOf k) (bOf k):=by
 unfold epsGaugeZ crossZ epsSixZ;rw [actual_order_pair,actual_order_pair,actual_order_pair];ring
lemma cert_epsSix_orientation:epsSixZ 0 1 2 3 4 5=1:=by decide
/-- Lower epsilon_{01}=−1, upper epsilon^{01}=+1. This choice is
consistent with the previously verified real chiral X doublet
orientation, not an unannounced convention change. -/
def epsDoubleZ(u v:Fin 2):ℤ:=(u.val:ℤ)-(v.val:ℤ)
def dMixedZ(g:Pair15)(u v:Axis×Fin 2):ℤ:=(deltaZ (aOf g) u.1*deltaZ (bOf g) v.1-deltaZ (aOf g) v.1*deltaZ (bOf g) u.1)*epsDoubleZ u.2 v.2
/-- BHS arXiv1506.01385 Eq4.6 cubic d-symbol in ascending orthonormal
27 basis. Physical tensor=dSymbolZ/√10; common normalization below. -/
def dSymbolZ:Idx→Idx→Idx→ℤ
 | .inl g,.inl h,.inl k=>epsGaugeZ g h k
 | .inl g,.inr u,.inr v=>dMixedZ g u v
 | .inr u,.inl g,.inr v=>dMixedZ g u v
 | .inr u,.inr v,.inl g=>dMixedZ g u v
 | _,_,_=>0
/-- Correct pair basis factor: wedge³ √2³/√80 and mixed εδ factor
(√2/2)/√5 agree at 1/√10. -/
lemma actual_d_normalization: (Real.sqrt 2)^3/Real.sqrt 80=1/Real.sqrt 10∧(Real.sqrt 2/2)/Real.sqrt 5=1/Real.sqrt 10:=by
 have A:Real.sqrt (80:ℝ)=(Real.sqrt 2)^3*Real.sqrt 10:=by
   calc _=Real.sqrt (2*(2*(2*10))) := by norm_num
        _=Real.sqrt 2*(Real.sqrt 2*(Real.sqrt 2*Real.sqrt 10)):=by rw [Real.sqrt_mul (by norm_num:0≤(2:ℝ)),Real.sqrt_mul (by norm_num:0≤(2:ℝ)),Real.sqrt_mul (by norm_num:0≤(2:ℝ))]
        _=_:=by ring
 have B:Real.sqrt (10:ℝ)=Real.sqrt 2*Real.sqrt 5:=by rw [←Real.sqrt_mul (by norm_num:0≤(2:ℝ))];norm_num
 have n2:Real.sqrt (2:ℝ)≠0:=(sqrt_pos.2 (by norm_num)).ne'
 have n5:Real.sqrt (5:ℝ)≠0:=(sqrt_pos.2 (by norm_num)).ne'
 have n10:Real.sqrt (10:ℝ)≠0:=(sqrt_pos.2 (by norm_num)).ne'
 constructor
 · rw [A];field_simp [n2,n10]
 · rw [B];field_simp [n2,n5];nlinarith [Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
/-- Integer coefficients for sparse column P+X expansion. -/
def cubicBase(i j k:Idx):ℤ:=dSymbolZ i j k
def cubicK(i j k:Idx):ℤ:=(xSupp i*xSupp j+xSupp i*xSupp k+xSupp j*xSupp k)*cubicBase i j k
def cubic10(i j k:Idx):ℤ:=(xSupp i+xSupp j+xSupp k)*cubicBase i j k
def cubic30(i j k:Idx):ℤ:=xSupp i*xSupp j*xSupp k*cubicBase i j k
def cubic01(i j k:Idx):ℤ:=xSign i*dSymbolZ (xPartner i) j k+xSign j*dSymbolZ i (xPartner j) k+xSign k*dSymbolZ i j (xPartner k)
def cubic11(i j k:Idx):ℤ:=xSign i*(xSupp j+xSupp k)*dSymbolZ (xPartner i) j k+xSign j*(xSupp i+xSupp k)*dSymbolZ i (xPartner j) k+xSign k*(xSupp i+xSupp j)*dSymbolZ i j (xPartner k)
def cubic21(i j k:Idx):ℤ:=xSign i*xSupp j*xSupp k*dSymbolZ (xPartner i) j k+xSign j*xSupp i*xSupp k*dSymbolZ i (xPartner j) k+xSign k*xSupp i*xSupp j*dSymbolZ i j (xPartner k)
def cubic02(i j k:Idx):ℤ:=xSign i*xSign j*dSymbolZ (xPartner i) (xPartner j) k+xSign i*xSign k*dSymbolZ (xPartner i) j (xPartner k)+xSign j*xSign k*dSymbolZ i (xPartner j) (xPartner k)
def cubic12(i j k:Idx):ℤ:=xSign i*xSign j*xSupp k*dSymbolZ (xPartner i) (xPartner j) k+xSign i*xSign k*xSupp j*dSymbolZ (xPartner i) j (xPartner k)+xSign j*xSign k*xSupp i*dSymbolZ i (xPartner j) (xPartner k)
def cubic03(i j k:Idx):ℤ:=xSign i*xSign j*xSign k*dSymbolZ (xPartner i) (xPartner j) (xPartner k)
def cubicOK(i j k:Idx):Prop:=cubic10 i j k=2*cubicK i j k∧cubic30 i j k=0∧cubic01 i j k=0∧cubic11 i j k=0∧cubic21 i j k=0∧cubic02 i j k= -cubicK i j k∧cubic12 i j k=0∧cubic03 i j k=0
instance cubicOKDecidable(i j k:Idx):Decidable (cubicOK i j k):=by unfold cubicOK;infer_instance
#print axioms actual_epsGauge
#print axioms actual_d_normalization
end AdS5CFT4.Moduli.ChiralE6
