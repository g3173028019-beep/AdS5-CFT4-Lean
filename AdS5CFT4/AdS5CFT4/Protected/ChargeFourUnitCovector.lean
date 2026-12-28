import AdS5CFT4.Protected.ChargeThreeFourOPE

/-! Complete normalized LMRS angular source on degree-four harmonics
for every balanced pp4 cubic, with the actual sphere-to-Fischer scale.
The unit metric uses the genuine factorial 4!, hence its inverse
sewing is not inferred from a selected null triplet or a pole fit. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Four
open Real MeasureTheory Finset MvPolynomial
open AdS5CFT4.Protected.ChiralKK
open AdS5CFT4.Protected.RoundFive AdS5CFT4.Protected.KK.Polarization
open AdS5CFT4.Protected.RoundFive.GeneralMoment
open AdS5CFT4.Protected.MixedExchange (bar bar_null scale_left scale_right)
open AdS5CFT4.Protected.MixedExchange.ChargeFour
open scoped ComplexConjugate

lemma measured_source_scale(k:ℕ):
 (harmonicScale (4+k):ℂ)/((2:ℂ)^k*(k.factorial:ℂ))*pairFactor k*24=(sphereTriple k 2 2:ℂ):=by
 unfold harmonicScale pairFactor sphereTriple magnitude
 push_cast
 rw [show 4+k=k+4 by omega,show k+2+2=k+4 by omega,show k+4+2=k+6 by omega]
 norm_num [Nat.factorial_succ 1,Nat.factorial_succ 0,show (2+2:ℕ)=4 by norm_num]
 have A:(k.factorial:ℂ)≠0:=by positivity
 have B:((k+6).factorial:ℂ)≠0:=by positivity
 field_simp [A,B,pow_ne_zero _ (by norm_num:(2:ℂ)≠0)] <;>ring

def unitWittenHarmonic(N n:ℕ)(a b:Six)(F:P)(x y z:E4):ℂ:=
 let d:=pairCharges n
 ((2*prefactor N*cubicVertex d*(∫Z,threeDensity d x y z Z ∂halfSpace 4)/
 sqrt (twoStrength N d.k₁*twoStrength N d.k₂*twoStrength N d.k₃):ℝ):ℂ)*pairSource (n+1) a b F

theorem actual_harmonic_vertex{N:ℕ}(hN:0<N)(n:ℕ)(a b:Six)(F:P)(ha:scalar a a=0)(hb:scalar b b=0)(HF:F.IsHomogeneous 4)(L:lap F=0)
 {x y z:E4}(xy:x≠y)(yz:y≠z)(xz:x≠z):
 unitWittenHarmonic N n a b F x y z=
 ((2*((n:ℝ)+3)/N*angularShape (pairCharges n).data x y z:ℝ):ℂ)*scalar a b^(n+1)*
 (Gaussian.inner (slot4 (bar a) (bar b)) F/24):=by
 let d:=pairCharges n
 let B:=sqrt (twoStrength N d.k₁*twoStrength N d.k₂*twoStrength N d.k₃)
 have A:pairSource (n+1) a b F=(sphereTriple d.p d.q d.r:ℂ)*scalar a b^(n+1)*Gaussian.inner (slot4 (bar a) (bar b)) F/24:=by
  rw [actual_pair_covector _ _ _ _ ha hb HF L]
  change _=(sphereTriple (n+1) 2 2:ℂ)*scalar a b^(n+1)*Gaussian.inner (slot4 (bar a) (bar b)) F/24
  rw [←measured_source_scale];ring
 unfold unitWittenHarmonic;dsimp only
 rw [(actual_contact d xy yz xz).2,A]
 calc _=((threeStrength N d/B*angularShape d.data x y z:ℝ):ℂ)*scalar a b^(n+1)*(Gaussian.inner (slot4 (bar a) (bar b)) F/24):=by
       unfold threeStrength;push_cast;ring
      _=_:=by unfold B d;rw [unit_three hN,pair_sites,sqrt_mul (by norm_num:0≤(4:ℝ)),sqrt_sq (by positivity:0≤(n:ℝ)+3)];norm_num

/-- The scalar part of the two unit harmonic covectors. Position factors
are already handled by the separate actual Witten exchange integral. -/
def unitPolarizedSource(N n:ℕ)(a b:Six):P:=C ((((2*((n:ℝ)+3)/N):ℝ):ℂ)*scalar a b^(n+1))*slot4 a b

def unitDualSource(N n:ℕ)(a b:Six):P:=C (conj ((((2*((n:ℝ)+3)/N):ℝ):ℂ)*scalar a b^(n+1)))*slot4 (bar a) (bar b)

theorem actual_sewn_metric(N n:ℕ)(a b c e:Six)(ha:scalar a a=0)(hb:scalar b b=0)(hc:scalar c c=0)(he:scalar e e=0):
 Gaussian.inner (unitDualSource N 0 a b) (unitPolarizedSource N n c e)/24=sewn N n a b c e:=by
 rw [unitDualSource,unitPolarizedSource,scale_left,scale_right,Complex.conj_conj,actual_tensor4 _ _ _ _ ha hb hc he]
 unfold sewn;push_cast;norm_num;ring

#print axioms measured_source_scale
#print axioms actual_harmonic_vertex
#print axioms actual_sewn_metric
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Four
