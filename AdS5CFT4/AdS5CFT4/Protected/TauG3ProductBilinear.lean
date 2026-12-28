import AdS5CFT4.Protected.TauG3TensorVertex
import AdS5CFT4.Protected.TauG3BilinearMass

/-! Two distinct original external-potential fields B(x)Y(y)
and C(x)Z(y). Polarize the actual full ten-dimensional field-
strength kinetic pairing bilinearly (not Hermitian). The
bidegrees (3,0) and (2,1) have no mixed component in the product
metric. The external measure density a⁵ is included here;
the internal sphere metric inverse factors are retained before
actual L⁵ sphere measure and harmonic integration. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauCubic
open Complex Finset
open scoped Classical ComplexConjugate

def spherePair(b:ℝ)(q:ℕ)(U V:Coeff):ℂ:=
 ∑J:Slot,if J.card=q then U J*V J/(((b^2)^q:ℝ):ℂ) else 0

lemma point_split(a b:ℝ)(A B C D A' B' C' D':ℂ)(I J:Slot):
 ((a^5:ℝ):ℂ)*(weight a b I J:ℂ)*
 ((if I.card=3 ∧ J.card=0 then A*B else 0)+(if I.card=2 ∧ J.card=1 then C*D else 0))*
 ((if I.card=3 ∧ J.card=0 then A'*B' else 0)+(if I.card=2 ∧ J.card=1 then C'*D' else 0))=
 (if I.card=3 then (hScale a 3:ℂ)*(timeSign I:ℂ)*A*A' else 0)*
  (if J.card=0 then B*B'/(((b^2)^0:ℝ):ℂ) else 0)+
 (if I.card=2 then (hScale a 2:ℂ)*(timeSign I:ℂ)*C*C' else 0)*
  (if J.card=1 then D*D'/(((b^2)^1:ℝ):ℂ) else 0):=by
 by_cases H:I.card=3 ∧ J.card=0
 · have N:¬(I.card=2 ∧ J.card=1):=by omega
   have L:I.card≠2:=by omega
   simp [H,H.1,H.2,N,L,weight,hScale,div_eq_mul_inv,mul_inv_rev]
   push_cast
   ring
 by_cases H':I.card=2 ∧ J.card=1
 · have L:I.card≠3:=by omega
   simp [H,H',H'.1,H'.2,L,weight,hScale,div_eq_mul_inv,mul_inv_rev]
   push_cast
   ring
 by_cases I3:I.card=3 <;>by_cases I2:I.card=2 <;>by_cases J0:J.card=0 <;>by_cases J1:J.card=1 <;>simp_all

lemma sphere_zero_pair(b:ℝ)(Y Z:Chart→ℂ)(y:Chart):
 spherePair b 0 (yField Y y) (yField Z y)=Y y*Z y:=by
 unfold spherePair yField
 simp [card_eq_zero]

#print axioms point_split
end AdS5CFT4.Protected.KK.ThreeForm.TauCubic
