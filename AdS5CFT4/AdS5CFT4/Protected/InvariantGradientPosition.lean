import AdS5CFT4.Protected.InvariantGradientCrossCoefficient
import AdS5CFT4.Protected.SingleBridgePolarization
/-! The four actual directional polarizations and separated propagator
weights. Each differentiated operator has exactly one exchanged edge.
This is an actual selected Wick monomial, not a complete interacting
four-point amplitude or a universal claim about multiple crossings. -/
noncomputable section
namespace AdS5CFT4.Protected.InvariantGradient
open MvPolynomial Finset MeasureTheory
open AdS5CFT4.Protected.TraceSplit (P centerDeriv)
open AdS5CFT4.Protected.SingleParticle (invariantU)
open AdS5CFT4.Protected.OneBridge (directionalJet directionalValue actual_directional_value)
open scoped Classical ComplexConjugate
variable {N:ℕ}
private lemma fin1:(Fin.succ (0:Fin 3))=(1:Fin 4):=rfl
private lemma fin2:(Fin.succ (Fin.succ (0:Fin 2)))=(2:Fin 4):=rfl
private lemma fin3:(Fin.succ (Fin.succ (Fin.succ (0:Fin 1))))=(3:Fin 4):=rfl

theorem literal_left(F H:P N)(z:Inputs N):
 readPacket (left F H) z=directionalJet F (z 0) (z 1)*directionalJet H (z 2) (z 3):=by
 unfold readPacket directionalJet
 rw [Fintype.sum_prod_type]
 simp only [Fin.prod_univ_succ,left,Matrix.cons_val_zero,Matrix.cons_val_one,
   Matrix.cons_val_succ,fin1,fin2,fin3,eval_X,prod_empty,mul_one]
 rw [sum_mul]
 apply sum_congr rfl;intro i _
 rw [mul_sum]
 apply sum_congr rfl;intro j _;ring

theorem literal_right(G K:P N)(z:Inputs N):
 readPacket (right G K) z=directionalJet G (z 0) (z 3)*directionalJet K (z 2) (z 1):=by
 unfold readPacket directionalJet
 rw [Fintype.sum_prod_type]
 simp only [Fin.prod_univ_succ,right,Matrix.cons_val_zero,Matrix.cons_val_one,
   Matrix.cons_val_succ,fin1,fin2,fin3,eval_X,prod_empty,mul_one]
 rw [sum_mul]
 apply sum_congr rfl;intro i _
 rw [mul_sum]
 apply sum_congr rfl;intro j _;ring

theorem original_left(F H:P N)(z:Inputs N):
 readPacket (left F H) z=
 deriv (directionalValue F (z 0) (z 1)) 0 *
 deriv (directionalValue H (z 2) (z 3)) 0:=by
 rw [literal_left,(actual_directional_value _ _ _).deriv,(actual_directional_value _ _ _).deriv]
theorem original_right(G K:P N)(z:Inputs N):
 readPacket (right G K) z=
 deriv (directionalValue G (z 0) (z 3)) 0 *
 deriv (directionalValue K (z 2) (z 1)) 0:=by
 rw [literal_right,(actual_directional_value _ _ _).deriv,(actual_directional_value _ _ _).deriv]

lemma jet_scale{p:ℕ}(F:P N)(HF:F.IsHomogeneous p)(a b:ℂ)(x y:Edge N→ℂ):
 directionalJet F (a•x) (b•y)=a^(p-1)*b*directionalJet F x y:=by
 unfold directionalJet
 simp_rw [Pi.smul_apply,smul_eq_mul,fun (e:Edge N)=>(HF.pderiv (i:=e)).eval_smul a x, mul_sum]
 apply sum_congr rfl;intro i _;ring

def scaled(w:Fin 4→ℝ)(z:Inputs N):Inputs N:=fun i=>(Real.sqrt (w i):ℂ)•z i
def scaleFactor(p q:ℕ)(w:Fin 4→ℝ):ℝ:=
 (Real.sqrt (w 0))^(p-1)*Real.sqrt (w 1)*(Real.sqrt (w 2))^(q-1)*Real.sqrt (w 3)

lemma left_scale{p q:ℕ}(F H:P N)(HF:F.IsHomogeneous p)(HH:H.IsHomogeneous q)(w:Fin 4→ℝ)(z:Inputs N):
 readPacket (left F H) (scaled w z)=(scaleFactor p q w:ℂ)*readPacket (left F H) z:=by
 rw [literal_left,literal_left]
 simp only [scaled]
 rw [jet_scale F HF,jet_scale H HH]
 unfold scaleFactor
 push_cast;ring
lemma right_scale{p q:ℕ}(G K:P N)(HG:G.IsHomogeneous p)(HK:K.IsHomogeneous q)(w:Fin 4→ℝ)(z:Inputs N):
 readPacket (right G K) (scaled w z)=(scaleFactor p q w:ℂ)*readPacket (right G K) z:=by
 rw [literal_right,literal_right]
 simp only [scaled]
 rw [jet_scale G HG,jet_scale K HK]
 unfold scaleFactor
 push_cast;ring

def separated(F G H K:P N)(w:Fin 4→ℝ):ℂ:=
 ∫z,conj (readPacket (left F H) (scaled w z))*readPacket (right G K) (scaled w z) ∂law N

lemma measured_position{p q:ℕ}(F G H K:P N)(HF:F.IsHomogeneous p)(HG:G.IsHomogeneous p)
 (HH:H.IsHomogeneous q)(HK:K.IsHomogeneous q)(w:Fin 4→ℝ)(hw:∀i,0≤w i):
 separated F G H K w=(w 0^(p-1)*w 1*w 2^(q-1)*w 3:ℝ)*innerPacket (left F H) (right G K):=by
 unfold separated innerPacket
 simp_rw [left_scale F H HF HH,right_scale G K HG HK,map_mul,Complex.conj_ofReal]
 have R(z:Inputs N):
  ((scaleFactor p q w:ℂ)*conj (readPacket (left F H) z))*
       ((scaleFactor p q w:ℂ)*readPacket (right G K) z)=
   ((scaleFactor p q w)^2:ℝ)*(conj (readPacket (left F H) z)*readPacket (right G K) z):=by
   push_cast;ring
 simp_rw [R,integral_const_mul]
 have E:scaleFactor p q w ^2=w 0^(p-1)*w 1*w 2^(q-1)*w 3:=by
   unfold scaleFactor
   simp only [mul_pow,←pow_mul]
   rw [Nat.mul_comm (p-1) 2,pow_mul,Real.sq_sqrt (hw 0),Nat.mul_comm (q-1) 2,pow_mul,
      Real.sq_sqrt (hw 2),Real.sq_sqrt (hw 1),Real.sq_sqrt (hw 3)]
 rw [E]

#print axioms original_left
#print axioms original_right
#print axioms measured_position
end AdS5CFT4.Protected.InvariantGradient
