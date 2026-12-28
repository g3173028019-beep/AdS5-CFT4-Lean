import AdS5CFT4.SUSY.PPWaveDynamicZeroCanonical
import AdS5CFT4.SUSY.PPWaveDynamicRow
/-! The actual eight zero modes, using a reusable finite
oscillator-label set (the ninth auxiliary label is excluded).
The selected real outgoing spinor row α gives the original
Q1 and RR Hamiltonian in their measured physical basis;
orthogonal rotation preserves the operator bilinear without
a swap of odd operators. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PPWaveDynamical
open CompactMixed
open PestunLocal (I8)
set_option backward.isDefEq.respectTransparency true
def modeLabel(i:I8):Color 3:=
 ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)] i
lemma modeLabel_inj:Function.Injective modeLabel:=by
 intro a b H
 fin_cases a<;>fin_cases b<;>simp [modeLabel] at H ⊢
def zeroSet:Finset (Color 3):=Finset.univ.image modeLabel
theorem zero_modes:zeroSet.card=8:=by
 rw [zeroSet,Finset.card_image_of_injective _ modeLabel_inj,Finset.card_univ,Fintype.card_fin]
def theta1rot: I8→Op 3:=fun i=>θ1 (modeLabel i)
def theta2rot: I8→Op 3:=fun i=>θ2 (modeLabel i)
def theta1orig(α:I8): I8→Op 3:=act (Rrow α)ᵀ theta1rot
def theta2orig(α:I8): I8→Op 3:=act (Rrow α*PiCh)ᵀ theta2rot
theorem restore_theta1(α:I8):act (Rrow α) (theta1orig α)=theta1rot:=by
 rw [theta1orig,←act_mul,Rrow_ortho,act_one]
theorem restore_theta2(α:I8):act (Rrow α) (act PiCh (theta2orig α))=theta2rot:=by
 rw [theta2orig,←act_mul,←act_mul,RPi_ortho,act_one]
lemma theta2_pi(α:I8):act PiCh (theta2orig α)=act (Rrow α)ᵀ theta2rot:=by
 rw [theta2orig,←act_mul,Matrix.transpose_mul,PiCh_sym,←mul_assoc,PiCh_square,one_mul]
lemma bilinear_rotate(A:M8)(u v:I8→Op 3):
 (∑a:I8,act Aᵀ u a*v a)=∑i:I8,u i*act A v i:=by
 simp only [act,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm]
 rw [Finset.sum_comm]
lemma physical_mass_rotation(α:I8):
 (∑a:I8,theta1orig α a*act PiCh (theta2orig α) a)=
 ∑i:I8,theta1rot i*theta2rot i:=by
 rw [theta1orig,theta2_pi,bilinear_rotate,←act_mul,Rrow_ortho,act_one]
def originalQ(α:I8)(t:ℝ):Op 3:=
 ∑i:I8,(Pop t (modeLabel i)*act (Rrow α) (theta1orig α) i-
 ((t:ℂ)^2) • (Xop t (modeLabel i)*act (Rrow α) (act PiCh (theta2orig α)) i))
def originalEnergy(α:I8)(t:ℝ):Op 3:=
 (∑i:I8,(1/2:ℂ) • (Pop t (modeLabel i)*Pop t (modeLabel i)+
                     ((t:ℂ)^4) • (Xop t (modeLabel i)*Xop t (modeLabel i))))+
 (Complex.I*(t:ℂ)^2) • (∑a:I8,theta1orig α a*act PiCh (theta2orig α) a)
theorem actualQ_zero(α:I8){t:ℝ}(ht:0<t):originalQ α t=realCharge zeroSet t:=by
 unfold originalQ
 rw [restore_theta1,restore_theta2]
 change (∑i:I8,qDensity t (modeLabel i))=_
 simp only [qDensity_actual ht,realCharge,Ssel,Tsel,zeroSet,Finset.sum_image modeLabel_inj.injOn,
     smul_sub,Finset.smul_sum,Finset.sum_sub_distrib]
 apply LinearMap.ext;intro v
 simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sub_apply,smul_sub,Finset.smul_sum,Finset.sum_sub_distrib]
theorem actualEnergy_zero(α:I8){t:ℝ}(ht:0<t):originalEnergy α t=wsH zeroSet t:=by
 unfold originalEnergy
 rw [physical_mass_rotation,Finset.smul_sum,←Finset.sum_add_distrib]
 change (∑i:I8,physicalEnergy t (modeLabel i))=_
 simp only [actual_zero_energy ht,wsH,occSel,zeroSet,Finset.sum_image modeLabel_inj.injOn,Finset.smul_sum]
theorem physical_zero_square(α:I8){t:ℝ}(ht:0<t):
 originalQ α t*originalQ α t=originalEnergy α t:=by
 rw [actualQ_zero α ht,charge_square,actualEnergy_zero α ht]
theorem physical_zero_selfadjoint(α:I8){t:ℝ}(ht:0<t):Adj (originalQ α t) (originalQ α t):=by
 rw [actualQ_zero α ht]
 exact charge_selfadjoint _ _
#print axioms zero_modes
#print axioms physical_mass_rotation
#print axioms physical_zero_square
#print axioms physical_zero_selfadjoint
end AdS5CFT4.SUSY.PPWaveDynamical
