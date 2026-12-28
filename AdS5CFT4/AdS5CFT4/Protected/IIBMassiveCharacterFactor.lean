import AdS5CFT4.Protected.IIBMassiveCharacterWeights
noncomputable section
namespace AdS5CFT4.Protected.IIBMassiveCharacter
def four(t x y:K):K:=(1+t*x*y)*(1+t*x*y⁻¹)*(1+t*x⁻¹*y)*(1+t*x⁻¹*y⁻¹)
def quartic(t A B:K):K:=1+A*t+B*t^2+A*t^3+t^4
lemma actual_four(t x y:K)(hx:x≠0)(hy:y≠0):four t x y=quartic t (spin x*spin y) ((spin x)^2+(spin y)^2-2):=by
 unfold four quartic spin
 field_simp [hx,hy] <;>ring
def q8(t A B C:K):K:=1+A*C*t+(B*(C^2-2)+A^2)*t^2+
 A*C*(C^2+B-3)*t^3+(C^4-4*C^2+2+A^2*(C^2-2)+B^2)*t^4+
 A*C*(C^2+B-3)*t^5+(B*(C^2-2)+A^2)*t^6+A*C*t^7+t^8
lemma actual_q8(t x A B:K)(hx:x≠0):quartic (t*x) A B*quartic (t*x⁻¹) A B=q8 t A B (spin x):=by
 unfold quartic q8 spin;field_simp [hx]<;>ring
def r8(t a b c S:K):K:=1+S*t+(a*b+a*c+b*c+2*(a+b+c)+4)*t^2+
 S*(a+b+c+1)*t^3+((a+b+c)^2+4*(a+b+c)+a*b*c+2)*t^4+
 S*(a+b+c+1)*t^5+(a*b+a*c+b*c+2*(a+b+c)+4)*t^6+S*t^7+t^8
lemma actual_q8_coeff(t C D E:K):q8 t (D*E) (D^2+E^2-2) C=r8 t (C^2-2) (D^2-2) (E^2-2) (C*D*E):=by
 unfold q8 r8;ring
lemma actual_read(t a b c S:K)(ht:t≠0):r8 t a b c S=t^4*((e1 (z t) a b c)^2+4*e1 (z t) a b c+e3 (z t) a b c+e1 (z t) a b c*(spin t*S)):=by
 unfold r8 e1 e3 spin z;field_simp [ht]<;>ring
def half(x y z' w:K):K:=four (x*y) z' w*four (x*y⁻¹) z' w
theorem actual_half(x y z' w:K)(hx:x≠0)(hy:y≠0)(hz:z'≠0)(hw:w≠0):half x y z' w=x^4*ch x y z' w:=by
 unfold half
 rw [actual_four (x*y) z' w hz hw,actual_four (x*y⁻¹) z' w hz hw,actual_q8 _ _ _ _ hy,actual_q8_coeff,z_spin y hy,z_spin z' hz,z_spin w hw,actual_read _ _ _ _ _ hx]
 unfold ch;rw [actual_bos];unfold ferm charS;ring
lemma ch_inv(x y z' w:K):ch x⁻¹ y z' w=ch x y z' w:=by
 have A:z x⁻¹=z x:=by simp [z,add_comm]
 have B:spin x⁻¹=spin x:=by simp [spin,add_comm]
 unfold ch;rw [actual_bos,actual_bos];unfold ferm charS;rw [A,B]
def full(x y z' w:K):K:=half x y z' w*half x⁻¹ y z' w
theorem actual_closed_character(x y z' w:K)(hx:x≠0)(hy:y≠0)(hz:z'≠0)(hw:w≠0):full x y z' w=(ch x y z' w)^2:=by
 unfold full
 rw [actual_half x y z' w hx hy hz hw,actual_half x⁻¹ y z' w (inv_ne_zero hx) hy hz hw,ch_inv]
 field_simp [hx]<;>ring
def raise(a z' w:K):K:=four a z' w*four a⁻¹ z' w
theorem actual_long_character(x y z' w:K)(hx:x≠0)(hy:y≠0)(hz:z'≠0)(hw:w≠0):
 raise (x*y) z' w*raise (x*y⁻¹) z' w=(ch x y z' w)^2:=by
 rw [←actual_closed_character x y z' w hx hy hz hw]
 unfold full half raise
 simp only [mul_inv_rev,inv_inv,mul_comm (y⁻¹) (x⁻¹),mul_comm y (x⁻¹)]
 ring
lemma ch_grade(x y z' w:K):ch (-x) y z' w=bos x y z' w-ferm x y z' w:=by
 have A:z (-x)=z x:=by unfold z;simp [inv_neg]
 have B:spin (-x)= -spin x:=by unfold spin;rw [inv_neg];ring
 unfold ch bos ferm charS;rw [A,B];ring
lemma actual_four_minus(t x y:K):four (-t) x y=(1-t*x*y)*(1-t*x*y⁻¹)*(1-t*x⁻¹*y)*(1-t*x⁻¹*y⁻¹):=by unfold four;ring
theorem actual_graded_character(x y z' w:K)(hx:x≠0)(hy:y≠0)(hz:z'≠0)(hw:w≠0):
 full (-x) y z' w=(bos x y z' w-ferm x y z' w)^2:=by rw [actual_closed_character (-x) y z' w (neg_ne_zero.mpr hx) hy hz hw,ch_grade]
#print axioms actual_half
#print axioms actual_closed_character
#print axioms actual_long_character
#print axioms actual_graded_character
end AdS5CFT4.Protected.IIBMassiveCharacter
