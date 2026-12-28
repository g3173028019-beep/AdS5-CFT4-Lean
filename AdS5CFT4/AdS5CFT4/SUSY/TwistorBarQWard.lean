import AdS5CFT4.SUSY.TwistorBarQRankTwo
import AdS5CFT4.SUSY.TwistorBarQWedge
/-! Actual conjugate dual odd Ward generator on a regular
NMHV five-bracket. The derivative of each genuine cofactor
is the already verified determinant first variation; the
degree-four numerator uses its actual multilinear first
variation and the denominator its product-rule logarithmic
variation. All external odd factors live in the exterior
algebra and multiply on the left. -/
noncomputable section
namespace AdS5CFT4.SUSY.TwistorBarQ
open Matrix Finset AdS5CFT4.Perturbative.Twistor
variable {V:Type*}[AddCommGroup V][Module ℂ V]
def sQ(z:Five)(χ:Fin 5→Fin 4→V)(a:Fin 4)(b:Fin 4):V:=∑i:Fin 5,rightU z a i • χ i b
def dq(z:Five)(χ:Fin 5→Fin 4→V)(a:Fin 4)(j:Fin 5)(b:Fin 4):V:=∑i:Fin 5,dc z a i j • χ i b
theorem actual_dq(z:Five)(χ:Fin 5→Fin 4→V)(a:Fin 4)(j:Fin 5)(b:Fin 4)(P:cofactor z 4≠0):
 dq z χ a j b=rightU z a j • fiveQ z χ b-cofactor z j • sQ z χ a b:=by
 unfold dq fiveQ sQ
 calc
  _=∑i:Fin 5,(rightU z a j • (cofactor z i • χ i b)-cofactor z j • (rightU z a i • χ i b)):=by
    apply sum_congr rfl;intro i _
    rw [actual_dc_rank_two z a P i j,sub_smul,smul_smul,smul_smul,mul_comm (rightU z a j),mul_comm (cofactor z j)]
  _=_:=by rw [sum_sub_distrib,←smul_sum,←smul_sum]
def dDelta(z:Five)(χ:Fin 5→Fin 4→V)(a:Fin 4)(j:Fin 5):ExteriorAlgebra ℂ V:=
 ∑b:Fin 4,wed (Function.update (fiveQ z χ) b (dq z χ a j b))
theorem actual_num_direction(z:Five)(χ:Fin 5→Fin 4→V)(a:Fin 4)(j:Fin 5)(P:cofactor z 4≠0):
 dDelta z χ a j=(4*rightU z a j) • fiveDelta z χ-cofactor z j • mix (fiveQ z χ) (sQ z χ a):=by
 unfold dDelta
 simp_rw [actual_dq z χ a j _ P]
 exact actual_wedge_lin _ _ _ _
def denLog(z:Five)(a:Fin 4)(j:Fin 5):ℂ:=∑i:Fin 5,dc z a i j/cofactor z i
def uTrace(z:Five)(a:Fin 4):ℂ:=∑i:Fin 5,rightU z a i/cofactor z i
lemma denLog_rank(z:Five)(a:Fin 4)(j:Fin 5)(P:∀i,cofactor z i≠0):
 denLog z a j=5*rightU z a j-cofactor z j*uTrace z a:=by
 have H(i:Fin 5):dc z a i j/cofactor z i=rightU z a j-cofactor z j*(rightU z a i/cofactor z i):=by
  rw [actual_dc_rank_two z a (P 4)]
  field_simp [P i] <;>ring
 unfold denLog uTrace
 simp_rw [H,sum_sub_distrib,←mul_sum]
 simp [nsmul_eq_mul]
/-- The first variation of the exterior numerator divided by the
true five-cofactor scalar denominator on its regular locus. -/
def dRatio(z:Five)(χ:Fin 5→Fin 4→V)(a:Fin 4)(j:Fin 5):ExteriorAlgebra ℂ V:=
 (fiveDenom z)⁻¹ • (dDelta z χ a j-denLog z a j • fiveDelta z χ)
lemma dRatio_rank(z:Five)(χ:Fin 5→Fin 4→V)(a:Fin 4)(j:Fin 5)(P:∀i,cofactor z i≠0):
 dRatio z χ a j=(fiveDenom z)⁻¹ • (-(rightU z a j • fiveDelta z χ)-
   cofactor z j • mix (fiveQ z χ) (sQ z χ a)+(cofactor z j*uTrace z a) • fiveDelta z χ):=by
 rw [dRatio,actual_num_direction z χ a j (P 4),denLog_rank z a j P]
 module
lemma weighted_ext_sum(χ:Fin 5→V)(c:Fin 5→ℂ)(v:ExteriorAlgebra ℂ V):
 (∑j:Fin 5,odd (χ j)*(c j • v))=odd (∑j:Fin 5,c j • χ j)*v:=by
 simp_rw [mul_smul_comm,←smul_mul_assoc]
 rw [←sum_mul]
 congr 1
 simp [odd,map_sum,map_smul]
def barQ(z:Five)(χ:Fin 5→Fin 4→V)(a b:Fin 4):ExteriorAlgebra ℂ V:=∑j:Fin 5,odd (χ j b)*dRatio z χ a j
/-- Exactly the conjugate odd differential of a regular five-bracket:
all four odd labels and all four bosonic derivative directions. -/
theorem actual_regular_barQ(z:Five)(χ:Fin 5→Fin 4→V)(a b:Fin 4)(P:∀i,cofactor z i≠0):
 barQ z χ a b=0:=by
 unfold barQ
 simp_rw [dRatio_rank z χ a _ P,mul_smul_comm,←smul_sum]
 simp only [mul_add,mul_sub,mul_neg,sum_add_distrib,sum_sub_distrib,sum_neg_distrib]
 rw [weighted_ext_sum,weighted_ext_sum,weighted_ext_sum]
 change (fiveDenom z)⁻¹ •
   (-(odd (sQ z χ a b)*fiveDelta z χ)-odd (fiveQ z χ b)*mix (fiveQ z χ) (sQ z χ a)+
    odd (∑j:Fin 5,(cofactor z j*uTrace z a) • χ j b)*fiveDelta z χ)=0
 have H:(∑j:Fin 5,(cofactor z j*uTrace z a) • χ j b)=uTrace z a • fiveQ z χ b:=by
  unfold fiveQ
  rw [smul_sum]
  apply sum_congr rfl;intro j _
  rw [smul_smul,mul_comm]
 rw [H,show odd (uTrace z a • fiveQ z χ b)=uTrace z a • odd (fiveQ z χ b) by simp [odd],smul_mul_assoc]
 change (fiveDenom z)⁻¹ •
   (-(odd (sQ z χ a b)*wed (fiveQ z χ))-odd (fiveQ z χ b)*mix (fiveQ z χ) (sQ z χ a)+
    uTrace z a • (odd (fiveQ z χ b)*wed (fiveQ z χ)))=0
 rw [duplicate_prefix,smul_zero,actual_mixed_row,sub_neg_eq_add,neg_add_cancel,add_zero,smul_zero]
#print axioms actual_dq
#print axioms actual_num_direction
#print axioms actual_regular_barQ
end AdS5CFT4.SUSY.TwistorBarQ
