import AdS5CFT4.Protected.MixedKKScalarSphere

/-! Actual degree-four SO(6) harmonic projection of the a²b²
symmetric Cartesian tensor. Both trace levels are retained. The
spherical source of a charge-three pair against EVERY degree-four
harmonic test is the measured complex Fischer covector. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.ChargeFour
open KK.Polarization RoundFive MvPolynomial Finset MeasureTheory
open RoundFive.GeneralMoment AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate

def mark4(a b:Six):P:=lin a^2*lin b^2
def mark2(a b:Six):P:=lin a*lin b
def slot4(a b:Six):P:=mark4 a b-C (2/5*scalar a b)*(radiusSq*mark2 a b)+C ((scalar a b)^2/40)*(radiusSq*radiusSq)

lemma mark4_hom(a b:Six):(mark4 a b).IsHomogeneous 4:=by
 unfold mark4
 convert ((lin_hom a).pow 2).mul ((lin_hom b).pow 2) using 1 <;>omega
lemma mark2_hom(a b:Six):(mark2 a b).IsHomogeneous 2:=by
 unfold mark2;exact (lin_hom a).mul (lin_hom b)

lemma lap_pair_pow(m n:ℕ)(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0):
 lap (lin a^m*lin b^n)=C (2*(m:ℂ)*(n:ℂ)*scalar a b)*(lin a^(m-1)*lin b^(n-1)):=by
 rw [lap_mul,linpow_lap _ _ ha,linpow_lap _ _ hb,zero_mul,mul_zero,zero_add,zero_add]
 have E(i:Axis):pderiv i (lin a^m)*pderiv i (lin b^n)=C ((m:ℂ)*(n:ℂ)*(a i*b i))*(lin a^(m-1)*lin b^(n-1)):=by
  rw [pderiv_pow,pderiv_pow,dlin,dlin]
  simp only [map_mul,map_natCast];ring
 simp_rw [E,←sum_mul,←map_sum]
 have G:(∑i:Axis,(m:ℂ)*(n:ℂ)*(a i*b i))=(m:ℂ)*(n:ℂ)*scalar a b:=by unfold scalar;rw [mul_sum]
 rw [G,show (2:P)=C (2:ℂ) from (map_ofNat C 2).symm,←mul_assoc,←map_mul]
 congr 1;ring

lemma lap_mark4(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0):lap (mark4 a b)=C (8*scalar a b)*mark2 a b:=by
 unfold mark4 mark2
 rw [lap_pair_pow 2 2 a b ha hb];norm_num [pow_one]
lemma lap_mark2(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0):lap (mark2 a b)=C (2*scalar a b):=by
 unfold mark2
 rw [←pow_one (lin a),←pow_one (lin b),lap_pair_pow 1 1 a b ha hb]
 norm_num
lemma lap_radial_mark(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0):lap (radiusSq*mark2 a b)=20*mark2 a b+C (2*scalar a b)*radiusSq:=by
 rw [homogeneous_metric_lap 2 _ (mark2_hom a b),lap_mark2 a b ha hb]
 norm_num [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_ofNat] <;>ring
lemma lap_radius4:lap (radiusSq*radiusSq)=32*radiusSq:=by
 rw [homogeneous_metric_lap 2 _ radiusSq_hom,lap_radius]
 norm_num [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_ofNat] <;>ring

theorem harmonic_slot4(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0):lap (slot4 a b)=0:=by
 have S(c:ℂ)(F:P):lap (C c*F)=C c*lap F:=by rw [C_mul',map_smul,←C_mul']
 rw [slot4,map_add,map_sub,S,S,lap_mark4 a b ha hb,lap_radial_mark a b ha hb,lap_radius4]
 rw [show (20:P)=C (20:ℂ) from (map_ofNat C 20).symm,show (32:P)=C (32:ℂ) from (map_ofNat C 32).symm]
 simp only [mul_add,←mul_assoc,←map_mul]
 rw [show (2/5*scalar a b)*(20:ℂ)=8*scalar a b by ring,
   show ((scalar a b)^2/40)*(32:ℂ)=(2/5*scalar a b)*(2*scalar a b) by ring]
 ring

lemma slot4_hom(a b:Six):(slot4 a b).IsHomogeneous 4:=by
 unfold slot4
 apply IsHomogeneous.add
 · apply IsHomogeneous.sub
   · exact mark4_hom _ _
   · exact ((radiusSq_hom.mul (mark2_hom a b))).C_mul _
 · exact (radiusSq_hom.mul radiusSq_hom).C_mul _

lemma projection_metric(a b:Six)(F:P)(L:lap F=0):Gaussian.inner (slot4 (bar a) (bar b)) F=Gaussian.inner (mark4 (bar a) (bar b)) F:=by
 rw [slot4,AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,scale_left,scale_left,lap_adj,lap_adj,L]
 simp [Gaussian.inner]

/-- The actual degree-four compact harmonic inner product of the projected
polarization, not an arbitrary tensor metric normalization. -/
theorem original_sphere_metric(a b c e:Six)(ha:scalar a a=0)(hb:scalar b b=0):
 (∫s:S,conj (eval (real6 s) (slot4 a b))*eval (real6 s) (slot4 c e) ∂angular)=
 (harmonicScale 4:ℂ)*Gaussian.inner (slot4 a b) (slot4 c e):=
 measured_harmonic 4 _ _ (slot4_hom a b) (slot4_hom c e) (harmonic_slot4 a b ha hb)

#print axioms lap_pair_pow
#print axioms harmonic_slot4
#print axioms projection_metric
#print axioms original_sphere_metric
end AdS5CFT4.Protected.MixedExchange.ChargeFour
