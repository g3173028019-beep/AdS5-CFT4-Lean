import AdS5CFT4.Protected.MixedKKHookSphere

/-! Genuine degree-three angular hook for two equal-charge-three
scalar waves. Their transverse current begins as a degree-five
ambient polynomial. The degree-three part has a necessary trace
subtraction proportional to the degree-one Killing vector; it is
not the pure cubic product. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.ThreeHook
open KK.Polarization RoundFive MvPolynomial Finset HookProjection
open scoped Classical ComplexConjugate

def kill1(a b:Six)(i:Axis):P:=C (a i)*lin b-C (b i)*lin a
def product(a b:Six):P:=lin a*lin b
def hook3(a b:Six)(i:Axis):P:=(product a b-C (scalar a b/4)*radiusSq)*kill1 a b i

lemma dk(a b:Six)(i j:Axis):pderiv j (kill1 a b i)=C (a i*b j-b i*a j):=by
 unfold kill1
 simp only [map_sub,pderiv_C_mul,dlin,←map_mul]
lemma dp(a b:Six)(i:Axis):pderiv i (product a b)=C (a i)*lin b+C (b i)*lin a:=by unfold product;rw [pderiv_mul,dlin,dlin];ring
lemma lk(a b:Six)(i:Axis):lap (kill1 a b i)=0:=by rw [dlap];simp [dk,pderiv_C]
lemma lp(a b:Six):lap (product a b)=C (2*scalar a b):=by
 rw [dlap]
 simp_rw [dp,map_add,pderiv_C_mul,dlin,←map_mul,←map_add,show ∀i:Axis,a i*b i+b i*a i=2*(a i*b i) from fun i=>by ring]
 rw [←map_sum,←mul_sum]
 rfl
lemma radial_kill(a b:Six):radial (kill1 a b)=0:=by
 unfold radial kill1
 simp_rw [mul_sub,show ∀i:Axis,X i*(C (a i)*lin b)=C (a i)*X i*lin b from fun i=>by ring,
 show ∀i:Axis,X i*(C (b i)*lin a)=C (b i)*X i*lin a from fun i=>by ring,sum_sub_distrib,←sum_mul]
 change lin a*lin b-lin b*lin a=0
 ring
lemma div_kill(a b:Six):div (kill1 a b)=0:=by unfold div;simp_rw [dk,mul_comm (a _) (b _),sub_self,map_zero,sum_const_zero]
lemma cross_p_kill(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0)(i:Axis):
 (∑j:Axis,pderiv j (product a b)*pderiv j (kill1 a b i))=C (scalar a b)*kill1 a b i:=by
 simp only [dp,dk,add_mul]
 have E(j:Axis):C (a j)*lin b*C (a i*b j-b i*a j)+C (b j)*lin a*C (a i*b j-b i*a j)=
  (C (a i)*C (a j*b j)-C (b i)*C (a j*a j))*lin b+
  (C (a i)*C (b j*b j)-C (b i)*C (b j*a j))*lin a:=by
  simp [map_sub,map_mul];ring
 simp_rw [E,sum_add_distrib,←sum_mul,sum_sub_distrib,←mul_sum,←map_sum]
 rw [show (∑j:Axis,a j*b j)=scalar a b from rfl,show (∑j:Axis,a j*a j)=scalar a a from rfl,
  show (∑j:Axis,b j*b j)=scalar b b from rfl,show (∑j:Axis,b j*a j)=scalar b a from rfl,ha,hb,scalar_symm b a]
 unfold kill1;simp;ring
lemma cross_radius_kill(a b:Six)(i:Axis):
 (∑j:Axis,pderiv j radiusSq*pderiv j (kill1 a b i))=2*kill1 a b i:=by
 simp_rw [dmetric,dk,show ∀j:Axis,2*X j*C (a i*b j-b i*a j)=2*(C (a i)*(C (b j)*X j)-C (b i)*(C (a j)*X j)) from fun j=>by simp [map_sub,map_mul];ring]
 rw [←mul_sum,sum_sub_distrib,←mul_sum,←mul_sum]
 rfl
lemma lp_kill(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0)(i:Axis):
 lap (product a b*kill1 a b i)=C (4*scalar a b)*kill1 a b i:=by
 rw [lap_mul,lp,lk,cross_p_kill _ _ ha hb]
 simp only [mul_zero,add_zero,map_mul,map_ofNat]
 ring
lemma lr_kill(a b:Six)(i:Axis):
 lap (radiusSq*kill1 a b i)=16*kill1 a b i:=by rw [lap_mul,lap_radius,lk,cross_radius_kill];ring

theorem actual_harmonic_hook3(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0)(i:Axis):lap (hook3 a b i)=0:=by
 unfold hook3
 rw [sub_mul,map_sub, mul_assoc, C_mul',map_smul,lp_kill _ _ ha hb,lr_kill]
 simp only [Algebra.smul_def,algebraMap_eq,map_mul,map_ofNat]
 rw [show (16:P)=C (16:ℂ) from (map_ofNat C 16).symm,←mul_assoc,←map_mul,show scalar a b/4*16=4*scalar a b by ring]
 simp only [map_mul,map_ofNat]
 ring

lemma actual_radial_hook3(a b:Six):radial (hook3 a b)=0:=by
 unfold radial hook3
 simp_rw [show ∀i:Axis,X i*((product a b-C (scalar a b/4)*radiusSq)*kill1 a b i)=
 (product a b-C (scalar a b/4)*radiusSq)*(X i*kill1 a b i) from fun i=>by ring,←mul_sum]
 rw [←radial,radial_kill,mul_zero]

lemma gradient_tangential(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0):
 (∑i:Axis,pderiv i (product a b)*kill1 a b i)=0:=by
 simp_rw [dp,kill1,show ∀i:Axis,(C (a i)*lin b+C (b i)*lin a)*(C (a i)*lin b-C (b i)*lin a)=
 C ((a i)^2)*lin b^2-C ((b i)^2)*lin a^2 from fun i=>by simp [map_pow];ring,sum_sub_distrib,←sum_mul,←map_sum]
 have A:(∑i:Axis,(a i)^2)=scalar a a:=by simp [scalar,pow_two]
 have B:(∑i:Axis,(b i)^2)=scalar b b:=by simp [scalar,pow_two]
 rw [A,B,ha,hb,map_zero,zero_mul,zero_mul,sub_zero]

theorem actual_div_hook3(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0):div (hook3 a b)=0:=by
 unfold div hook3
 simp only [pderiv_mul,dk,map_sub,pderiv_C_mul,dmetric,mul_comm (a _) (b _),sub_self,map_zero,mul_zero,add_zero,sub_mul,sum_sub_distrib]
 rw [gradient_tangential _ _ ha hb]
 have E:(∑i:Axis,C (scalar a b/4)*(2*X i)*kill1 a b i)=0:=by
  simp_rw [show ∀i:Axis,C (scalar a b/4)*(2*X i)*kill1 a b i=C (scalar a b/4)*2*(X i*kill1 a b i) from fun i=>by ring,←mul_sum]
  rw [←radial,radial_kill,mul_zero]
 simp [E]

lemma hook3_hom(a b:Six)(i:Axis):(hook3 a b i).IsHomogeneous 3:=by
 unfold hook3 product kill1
 have A: (lin a*lin b-C (scalar a b/4)*radiusSq).IsHomogeneous 2:=((lin_hom a).mul (lin_hom b)).sub (radiusSq_hom.C_mul _)
 have B:(C (a i)*lin b-C (b i)*lin a).IsHomogeneous 1:=((lin_hom b).C_mul _).sub ((lin_hom a).C_mul _)
 exact A.mul B

#print axioms actual_harmonic_hook3
#print axioms actual_radial_hook3
#print axioms actual_div_hook3
end AdS5CFT4.Protected.MixedExchange.ThreeHook
