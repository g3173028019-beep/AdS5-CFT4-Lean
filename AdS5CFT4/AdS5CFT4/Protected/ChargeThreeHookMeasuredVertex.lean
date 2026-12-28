import AdS5CFT4.Protected.ChargeThreeHookAngular

/-! Actual round S5 cubic angular coupling of the equal charge-three
scalar current to every degree-three transverse vector harmonic.
The removed radius² Killing trace is genuinely orthogonal in the
measured Fischer pairing, and the extra sphere trace moment is
computed from the actual raised-pair theorem. This fixes the
angular covector independently of the remaining IIB cubic action
coefficient in the massive vector exchange. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.ThreeHook
open KK.Polarization RoundFive MvPolynomial Finset HookProjection
open RoundFive.GeneralMoment
open AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical ComplexConjugate

def current3(a b:Six)(i:Axis):P:=C (3:ℂ)*(product a b)^2*kill1 a b i
lemma actual_scalar_derivative(a b:Six)(i:Axis):
 current3 a b i=lin b^3*pderiv i (lin a^3)-lin a^3*pderiv i (lin b^3):=by
 unfold current3 product kill1
 simp only [pderiv_pow,dlin,show 3-1=2 by decide,map_ofNat]
 ring

lemma gradient_square(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0):
 (∑i:Axis,pderiv i (product a b)*pderiv i (product a b))=C (2*scalar a b)*product a b:=by
 simp_rw [dp,show ∀i:Axis,(C (a i)*lin b+C (b i)*lin a)*(C (a i)*lin b+C (b i)*lin a)=
 C ((a i)^2)*lin b^2+C ((b i)^2)*lin a^2+C (2*(a i*b i))*product a b from fun i=>by unfold product;simp [map_pow,map_mul,map_ofNat];ring,
 sum_add_distrib,←sum_mul,←map_sum]
 have A:(∑i:Axis,(a i)^2)=scalar a a:=by simp [scalar,pow_two]
 have B:(∑i:Axis,(b i)^2)=scalar b b:=by simp [scalar,pow_two]
 rw [A,B,ha,hb,←mul_sum]
 simp [scalar]

lemma product_lap_square(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0):
 lap ((product a b)^2)=C (8*scalar a b)*product a b:=by
 rw [pow_two,lap_mul,lp,gradient_square _ _ ha hb]
 simp only [map_mul,map_ofNat]
 ring
lemma cross_squared(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0)(i:Axis):
 (∑j:Axis,pderiv j ((product a b)^2)*pderiv j (kill1 a b i))=
 C (2*scalar a b)*product a b*kill1 a b i:=by
 have E(j:Axis):pderiv j ((product a b)^2)=2*product a b*pderiv j (product a b):=by rw [pderiv_pow];simp
 simp_rw [E,mul_assoc,←mul_sum]
 rw [cross_p_kill _ _ ha hb]
 simp only [map_mul,map_ofNat]
 ring
lemma current_lap(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0)(i:Axis):
 lap (current3 a b i)=C (36*scalar a b)*(product a b*kill1 a b i):=by
 unfold current3
 rw [mul_assoc,C_mul',map_smul,lap_mul,product_lap_square _ _ ha hb,lk,cross_squared _ _ ha hb]
 simp only [Algebra.smul_def,algebraMap_eq,mul_zero,add_zero,map_mul,map_ofNat]
 ring

lemma product_hom(a b:Six):(product a b).IsHomogeneous 2:=(lin_hom a).mul (lin_hom b)
lemma kill_hom(a b:Six)(i:Axis):(kill1 a b i).IsHomogeneous 1:=((lin_hom b).C_mul _).sub ((lin_hom a).C_mul _)
lemma current_hom(a b:Six)(i:Axis):(current3 a b i).IsHomogeneous 5:=by
 unfold current3
 exact (((product_hom a b).pow 2).C_mul _).mul (kill_hom a b i)

lemma transverse_current(a b:Six):radial (current3 a b)=0:=by
 unfold radial current3
 simp_rw [show ∀i:Axis,X i*(C (3:ℂ)*(product a b)^2*kill1 a b i)=C (3:ℂ)*(product a b)^2*(X i*kill1 a b i) from fun i=>by ring,←mul_sum]
 rw [←radial,radial_kill,mul_zero]

lemma exact_angular_component(a b:Six)(V:VPoly)(i:Axis)(h:lap (V i)=0):
 Gaussian.inner (V i) (product a b*kill1 a b i)=Gaussian.inner (V i) (hook3 a b i):=by
 have E:product a b*kill1 a b i=hook3 a b i+C (scalar a b/4)*(radiusSq*kill1 a b i):=by unfold hook3;ring
 rw [E,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,scale_right]
 have Z:Gaussian.inner (V i) (radiusSq*kill1 a b i)=0:=by rw [←inner_conj,lap_adj,h];simp [Gaussian.inner_coeff]
 rw [Z,mul_zero,add_zero]

theorem actual_sphere_current3(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0)(V:VPoly)
 (H:∀i,(V i).IsHomogeneous 3)(L:∀i,lap (V i)=0):
 spherePair V (current3 a b)=(3/2*scalar a b)*spherePair V (hook3 a b):=by
 rw [sphere_pair 3 V _ H L (hook3_hom _ _)]
 unfold spherePair pairing
 simp_rw [measured_raised 3 _ _ (H _) (current_hom _ _ _) (L _),current_lap _ _ ha hb,scale_right,exact_angular_component _ _ V _ (L _),←Finset.mul_sum]
 have E:(harmonicScale 4:ℂ)/2*(36*scalar a b)=(3/2*scalar a b)*(harmonicScale 3:ℂ):=by
  unfold harmonicScale;push_cast;norm_num;ring
 rw [←mul_assoc,E,mul_assoc]

#print axioms actual_scalar_derivative
#print axioms transverse_current
#print axioms actual_sphere_current3
end AdS5CFT4.Protected.MixedExchange.ThreeHook
