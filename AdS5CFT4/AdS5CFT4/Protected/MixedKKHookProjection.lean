import AdS5CFT4.Protected.MixedKKMeasuredMetric
import AdS5CFT4.Protected.MixedKKHookMetric
/-! Actual harmonic transverse hook projector for arbitrary external
null scalar polarizations y,z. It is not valid to assume the two
external null polarizations are mutually orthogonal. For raw degree
n+1 (n=k+1 here), the tangent raw hook has a nonzero divergence
n(y·z)(y·X)^n. A measured scalar-gradient subtraction/addition
is required. Both ambient harmonic and transversality conditions
are checked using literal Cartesian polynomial derivatives. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.HookProjection
open KK.Polarization RoundFive MvPolynomial Finset
abbrev VPoly:=Axis→P
def raw(k:ℕ)(y z:Six):VPoly:=fun i=>C (z i)*lin y^(k+2)-C (y i)*(lin z*lin y^(k+1))
def grad(k:ℕ)(y:Six):VPoly:=fun i=>((k+1:ℕ):P)*(radiusSq*C (y i)*lin y^k-X i*lin y^(k+1))
def correction(k:ℕ)(y z:Six):ℂ:=scalar y z/((k:ℂ)+5)
def projected(k:ℕ)(y z:Six):VPoly:=fun i=>raw k y z i+C (correction k y z)*grad k y i
def radial(V:VPoly):P:=∑ i,X i*V i
def div(V:VPoly):P:=∑ i,pderiv i (V i)
def pin(i:Axis):Six:=Pi.single i 1
lemma lin_pin(i:Axis):lin (pin i)=X i:=by
 unfold lin pin;simp [Pi.single_apply]
lemma dot_pin(i:Axis)(y:Six):scalar (pin i) y=y i:=by simp [pin,scalar,Pi.single_apply]
lemma lap_Xpow(k:ℕ)(y:Six)(hy:scalar y y=0)(i:Axis):
 lap (X i*lin y^(k+1))=C (2*((k:ℂ)+1)*y i)*lin y^k:=by
 rw [←lin_pin i,show lin (pin i)*lin y^(k+1)=mark k (pin i) y from rfl,marked_lap k _ y hy,dot_pin]
lemma lap_raw(k:ℕ)(y z:Six)(hy:scalar y y=0)(i:Axis):
 lap (raw k y z i)=-C (2*((k:ℂ)+1)*scalar y z*y i)*lin y^k:=by
 unfold raw
 rw [map_sub,C_mul',map_smul,linpow_lap _ y hy,smul_zero,C_mul',map_smul,show lin z*lin y^(k+1)=mark k z y from rfl,marked_lap k z y hy,scalar_symm z y]
 simp only [zero_sub,Algebra.smul_def,MvPolynomial.algebraMap_eq]
 rw [←mul_assoc,←map_mul,show y i*(2*((k:ℂ)+1)*scalar y z)=2*((k:ℂ)+1)*scalar y z*y i by ring]
 ring
lemma lap_grad(k:ℕ)(y:Six)(hy:scalar y y=0)(i:Axis):
 lap (grad k y i)=C (2*((k:ℂ)+1)*((k:ℂ)+5)*y i)*lin y^k:=by
 unfold grad
 have H:(C (y i)*lin y^k).IsHomogeneous k:=by simpa using ((lin_hom y).pow k).C_mul (y i)
 have E:lap (C (y i)*lin y^k)=0:=by rw [C_mul',map_smul,linpow_lap _ y hy,smul_zero]
 rw [show ((k+1:ℕ):P)=C ((k:ℂ)+1) by simp,C_mul',map_smul,map_sub,mul_assoc,homogeneous_metric_lap k _ H,E,mul_zero,add_zero,lap_Xpow k y hy i]
 simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]
 rw [mul_sub]
 simp only [←mul_assoc,←map_mul,←sub_mul,←map_sub]
 rw [show (((k:ℂ)+1)*(4*(k:ℂ)+12)-((k:ℂ)+1)*2*((k:ℂ)+1))*y i=2*((k:ℂ)+1)*((k:ℂ)+5)*y i by ring]
theorem harmonic(k:ℕ)(y z:Six)(hy:scalar y y=0)(i:Axis):lap (projected k y z i)=0:=by
 unfold projected
 rw [map_add,C_mul',map_smul,lap_raw k y z hy i,lap_grad k y hy i]
 simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]
 have H:((k:ℂ)+5)≠0:=by exact_mod_cast (show k+5≠0 by omega)
 have E:correction k y z*(2*((k:ℂ)+1)*((k:ℂ)+5)*y i)=2*((k:ℂ)+1)*scalar y z*y i:=by
   unfold correction;field_simp [H] <;>ring
 rw [←mul_assoc,←map_mul,E,neg_mul,neg_add_cancel]
lemma radial_raw(k:ℕ)(y z:Six):radial (raw k y z)=0:=by
 unfold radial raw
 simp_rw [mul_sub,show ∀ i:Axis,X i*(C (z i)*lin y^(k+2))=C (z i)*X i*lin y^(k+2) by intro;ring,
  show ∀ i:Axis,X i*(C (y i)*(lin z*lin y^(k+1)))=C (y i)*X i*(lin z*lin y^(k+1)) by intro;ring]
 rw [sum_sub_distrib,←sum_mul,←sum_mul]
 change lin z*lin y^(k+2)-lin y*(lin z*lin y^(k+1))=0
 rw [pow_succ (lin y) (k+1)];ring
lemma radial_grad(k:ℕ)(y:Six):radial (grad k y)=0:=by
 unfold radial grad
 simp_rw [mul_sub,show ∀ i:Axis,X i*(((k+1:ℕ):P)*(radiusSq*C (y i)*lin y^k))=
 (((k+1:ℕ):P)*radiusSq*lin y^k)*(C (y i)*X i) by intro;ring,
 show ∀ i:Axis,X i*(((k+1:ℕ):P)*(X i*lin y^(k+1)))=(((k+1:ℕ):P)*lin y^(k+1))*X i^2 by intro;ring]
 rw [sum_sub_distrib,←mul_sum,←mul_sum]
 change (((k+1:ℕ):P)*radiusSq*lin y^k)*lin y-(((k+1:ℕ):P)*lin y^(k+1))*radiusSq=0
 rw [pow_succ (lin y) k];ring
theorem tangent(k:ℕ)(y z:Six):radial (projected k y z)=0:=by
 unfold projected radial
 simp_rw [mul_add,show ∀i:Axis,X i*(C (correction k y z)*grad k y i)=C (correction k y z)*(X i*grad k y i) by intro;ring]
 rw [sum_add_distrib,←mul_sum,←radial,←radial,radial_raw,radial_grad,mul_zero,add_zero]
lemma derivative_raw(k:ℕ)(y z:Six)(i:Axis):
 pderiv i (raw k y z i)=C (((k:ℂ)+1)*y i*z i)*lin y^(k+1)-C (((k:ℂ)+1)*(y i)^2)*(lin z*lin y^k):=by
 unfold raw
 simp only [map_sub,pderiv_C_mul,pderiv_mul,pderiv_pow,dlin,show k+2-1=k+1 by omega,Nat.add_sub_cancel]
 simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
 push_cast
 simp only [map_add,map_mul,map_ofNat,map_natCast,map_one,pderiv_C,pow_two,zero_mul,sub_zero,zero_sub]
 ring
lemma divergence_raw(k:ℕ)(y z:Six)(hy:scalar y y=0):div (raw k y z)=C (((k:ℂ)+1)*scalar y z)*lin y^(k+1):=by
 unfold div
 simp_rw [derivative_raw,sum_sub_distrib,←sum_mul,←map_sum,←mul_sum]
 have E:(∑ i:Axis,y i^2)=scalar y y:=by simp [scalar,pow_two]
 rw [E,hy,mul_zero,map_zero,zero_mul,sub_zero]
 congr 2
 unfold scalar
 rw [Finset.mul_sum];apply sum_congr rfl;intro i _;ring
lemma derivative_grad(k:ℕ)(y:Six)(i:Axis):
 pderiv i (grad k y i)=((k+1:ℕ):P)*(
 (1-(k:P))*(C (y i)*X i)*lin y^k-lin y^(k+1)+
 (k:P)*C (y i^2)*radiusSq*lin y^(k-1)):=by
 unfold grad
 rw [show ((k+1:ℕ):P)=C ((k:ℂ)+1) by simp,pderiv_C_mul]
 simp only [map_sub,pderiv_mul,pderiv_pow,dmetric,dlin,pderiv_C,pderiv_X_self,zero_mul,mul_zero,zero_add,add_zero,one_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,map_mul,map_pow]
 ring
lemma divergence_grad(k:ℕ)(y:Six)(hy:scalar y y=0):div (grad k y)= -C (((k:ℂ)+1)*((k:ℂ)+5))*lin y^(k+1):=by
 unfold div
 simp_rw [derivative_grad,←mul_sum,sum_add_distrib,sum_sub_distrib]
 have A:(∑ i:Axis,(1-(k:P))*(C (y i)*X i)*lin y^k)=(1-(k:P))*lin y^(k+1):=by
   rw [←sum_mul,←mul_sum]
   change (1-(k:P))*lin y*lin y^k=_
   rw [pow_succ' (lin y) k];ring
 have B:(∑ i:Axis,lin y^(k+1))=6*lin y^(k+1):=by norm_num [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
 have F:(∑ i:Axis,(k:P)*C (y i^2)*radiusSq*lin y^(k-1))=0:=by
   simp_rw [show ∀ i:Axis,(k:P)*C (y i^2)*radiusSq*lin y^(k-1)=((k:P)*radiusSq*lin y^(k-1))*C (y i^2) by intro;ring]
   rw [←mul_sum,←map_sum,show (∑ i:Axis,y i^2)=scalar y y by simp [scalar,pow_two],hy,map_zero,mul_zero]
 rw [A,B,F]
 simp only [add_zero,map_mul,map_add,map_ofNat,map_one,map_natCast]
 push_cast;ring
theorem transverse(k:ℕ)(y z:Six)(hy:scalar y y=0):div (projected k y z)=0:=by
 unfold projected div
 simp_rw [map_add,pderiv_C_mul,sum_add_distrib,←mul_sum]
 change div (raw k y z)+C (correction k y z)*div (grad k y)=_
 rw [divergence_raw k y z hy,divergence_grad k y hy]
 have H:((k:ℂ)+5)≠0:=by exact_mod_cast (show k+5≠0 by omega)
 have E:correction k y z*(((k:ℂ)+1)*((k:ℂ)+5))=((k:ℂ)+1)*scalar y z:=by
   unfold correction;field_simp [H] <;>ring
 simp only [neg_mul,mul_neg]
 rw [←mul_assoc,←map_mul,E]
 ring
end AdS5CFT4.Protected.MixedExchange.HookProjection
#print axioms AdS5CFT4.Protected.MixedExchange.HookProjection.harmonic
#print axioms AdS5CFT4.Protected.MixedExchange.HookProjection.tangent
#print axioms AdS5CFT4.Protected.MixedExchange.HookProjection.transverse
