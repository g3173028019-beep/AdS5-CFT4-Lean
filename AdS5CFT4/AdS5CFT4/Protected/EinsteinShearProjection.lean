import AdS5CFT4.Protected.EinsteinShearFeynman
import AdS5CFT4.Protected.BFExchangeOPE
import AdS5CFT4.Protected.DerivativeContactKernel
/-! # Zero-transfer graviton source from two separated, logarithmic BF scalar legs
Integrate the actual off-diagonal minimal-coupling stress over the four
boundary directions at fixed depth. Derivatives act on the two independently
normalized external scalar solutions, not on a prescribed radial source. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.EinsteinShear
open Real Set Filter MeasureTheory Contact
def shape (p z t:ℝ):=z*(t^3/(1+t)^8)/(z^2+t*p/(1+t)^2)^4
def shapeZ (p z:ℝ):=∫ t,shape p z t ∂rayMeasure
def gradLeg (i:I) (z:ℝ) (u a:E4):=deriv (fun w=>BF.propagator z (dist (u+step i w) a^2)) 0
def source (i j:I) (a b:E4) (z:ℝ):=∫ u:E4,(gradLeg i z u a*gradLeg j z u b+gradLeg j z u a*gradLeg i z u b)/z^3

private lemma affine (t:ℝ) (a b:E4) (i:I):
    Contact.center t a b i=(1/(1+t))*a i+(1-1/(1+t))*b i:=by simp [Contact.center,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
lemma projection {z t:ℝ} (hz:0<z) (ht:0<t) {i j:I} (ij:i≠j) (a b:E4):
    (∫ u,signedMix z i j a b t u)=
    -(a i-b i)*(a j-b j)*(π^2/20)*(t^3/(1+t)^8)/(z^2+t*dist a b^2/(1+t)^2)^4:=by
  let c:=Contact.center t a b
  let M:=z^2+shiftMass t (dist a b)
  have C:0<1+t:=by positivity
  have hM:0<M:=by dsimp [M,shiftMass];positivity
  let f:=fun u=>signedMix z i j a b t u
  have E (u:E4):f (u+c)=t^2/(1+t)^6*((u i+(c i-a i))*(u j+(c j-b j))*weight 6 M u 0):=by
    have Q:=square ht z (u+c) a b
    change den z (u+c) a+t*den z (u+c) b=(1+t)*(dist (u+c) c^2+M) at Q
    have D:dist (u+c) c=‖u‖:=by simp [dist_eq_norm]
    unfold f signedMix mix num weight;rw [Q,D,dist_zero_right];simp only [PiLp.add_apply,mul_pow,div_eq_mul_inv,mul_inv_rev]
    generalize (1+t)^6=l
    generalize (‖u‖^2+M)^6=m
    ring
  have H:=integral_add_right_eq_self (μ:=volume) f c
  rw [integral_congr_ae (ae_of_all _ E),integral_const_mul,shifted_moment hM ij] at H
  change (∫ u,f u)=_;rw [←H];dsimp only [c,M,shiftMass];rw [affine,affine]
  field_simp [C.ne'];ring

lemma gradient {z:ℝ} (hz:0<z) (i:I) (u a:E4):
    gradLeg i z u a= -4*BF.normC*z^2*(u i-a i)/(den z u a)^3:=by
  have eq (w:ℝ):BF.propagator z (dist (u+step i w) a^2)=BF.normC*Kraw 2 z (u+step i w) a:=
    BFExchange.bf_leg (z,u+step i w) a
  unfold gradLeg;simp_rw [eq];rw [deriv_const_mul_field,Four.Derivative.horizontal hz,Kraw,rpow_two,den]
  have D:0<z^2+dist u a^2:=by positivity
  rw [add_comm (dist u a^2)];field_simp [D.ne'];ring

theorem true_source {z:ℝ} (hz:0<z) {i j:I} (ij:i≠j) (a b:E4):
    source i j a b z= -48*π^2*BF.normC^2*(a i-b i)*(a j-b j)*shapeZ (dist a b^2) z:=by
  have E (u:E4):(gradLeg i z u a*gradLeg j z u b+gradLeg j z u a*gradLeg i z u b)/z^3=
      (16*BF.normC^2*z)*(core z i j a b u+core z j i a b u):=by
    simp only [gradient hz,core,num];have A:=den_pos hz u a;have B:=den_pos hz u b
    field_simp [hz.ne',A.ne',B.ne'] <;> ring
  have P (k l:I) (kl:k≠l):(∫ t,(∫ u,signedMix z k l a b t u) ∂rayMeasure)=
      (-(a k-b k)*(a l-b l)*(π^2/20)/z)*shapeZ (dist a b^2) z:=by
    unfold shapeZ;rw [←integral_const_mul]
    apply integral_congr_ae;filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw [projection hz ht kl,shape];field_simp [hz.ne'] <;> ring
  unfold source;simp_rw [E];rw [integral_const_mul,integral_add (coreL1 hz i j a b) (coreL1 hz j i a b),feynman_shear hz,feynman_shear hz,P i j ij,P j i ij.symm]
  field_simp [hz.ne'] <;> ring
end AdS5CFT4.Protected.Witten.EinsteinShear
#print axioms AdS5CFT4.Protected.Witten.EinsteinShear.true_source
