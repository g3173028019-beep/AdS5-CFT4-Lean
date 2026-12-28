import AdS5CFT4.Protected.ChargeThreeBFMellin
import AdS5CFT4.Protected.ChargeTwoEqualPairSphere
import AdS5CFT4.Protected.ChiralThreeDictionary

/-! Absolute normalized primary BF scalar pole in the actual charge-three
channel, and the genuine equal-pair degree-two spherical covectors.
The primary real-strip residue is distinct from the descendant rational
pole of the analytically represented scalar exchange. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33BF
open Real MeasureTheory Set Filter MvPolynomial
open AdS5CFT4.Protected.ChiralKK
open AdS5CFT4.Protected.RoundFive AdS5CFT4.Protected.KK.Polarization
open AdS5CFT4.Protected.MixedExchange (bar slot slot_hom slot_harmonic physical_sewing exchangeTensor scale_left scale_right)
open AdS5CFT4.Protected.MixedExchange.ChargeTwoEqual
open scoped Topology ComplexConjugate

def pairCharges(n:ℕ):Charges:=⟨n+2,1,1,by omega,by omega,by omega⟩
lemma pair_sites(n:ℕ):sites (pairCharges n)=2*((n:ℝ)+3)^2:=by
 unfold sites pairCharges Charges.k₁ Charges.k₂ Charges.k₃;push_cast;ring

lemma pair_contact(n:ℕ):contactCoefficient (pairCharges n).data=π^2/(2*((n:ℝ)+2)^2):=by
 rw [contact_in_gamma]
 unfold spaceGamma pairCharges Charges.k₁ Charges.k₂ Charges.k₃ Charges.m
 push_cast;norm_num [Gamma_nat_eq_factorial]
 have P:0<(n:ℝ)+2:=by positivity
 have H:=Gamma_add_one P.ne'
 rw [show (n:ℝ)+2+1=(n:ℝ)+3 by ring] at H
 simp only [show (n:ℝ)+2+1=(n:ℝ)+3 by ring,show (n:ℝ)+2+1+1-2=(n:ℝ)+2 by ring]
 rw [H]
 field_simp [P.ne',(Gamma_pos_of_pos P).ne'] <;>ring

def normalizedCubicProduct(g h:ℝ)(n:ℕ):ℝ:=
 g*h*(source 3)^2*(source (n+3))^2*(source 2)^2*contactCoefficient (pairCharges 0).data*contactCoefficient (pairCharges n).data/
 (response 3*response (n+3)*response 2)

def ampFactor(g h:ℝ)(n:ℕ):ℝ:=g*h*(source 3)^2*(source (n+3))^2/(response 3*response (n+3))
def normalizedAmplitude(g h:ℝ)(n:ℕ)(S:ℝ):ℝ:=ampFactor g h n*bareTotal ((n:ℝ)+3) S

lemma actual_cubic_product(g h:ℝ)(n:ℕ):normalizedCubicProduct g h n=g*h/(64*π^2*((n:ℝ)+2)):=by
 unfold normalizedCubicProduct
 rw [pair_contact 0,pair_contact n,leg_response (by norm_num:2≤3),leg_response (show 2≤n+3 by omega),leg_response (by norm_num:2≤2)]
 push_cast;norm_num only [Nat.cast_ofNat,zero_add,show (3:ℝ)-1=2 by norm_num,show (2:ℝ)-1=1 by norm_num,one_mul,mul_one,one_pow]
 have H:0<(n:ℝ)+2:=by positivity
 field_simp [H.ne',pi_ne_zero,(positive_source (by norm_num:2≤3)).ne',(positive_source (by omega:2≤n+3)).ne',(positive_source (by norm_num:2≤2)).ne']
 ring

lemma factor_read(g h:ℝ)(n:ℕ):ampFactor g h n=g*h*((n:ℝ)+2)/(2*π^4):=by
 unfold ampFactor
 rw [leg_response (by norm_num:2≤3),leg_response (show 2≤n+3 by omega)]
 push_cast;norm_num only [show (3:ℝ)-1=2 by norm_num]
 have H:0<(n:ℝ)+2:=by positivity
 field_simp [H.ne',pi_ne_zero,(positive_source (by norm_num:2≤3)).ne',(positive_source (by omega:2≤n+3)).ne'] <;>ring

def residueRatio(n:ℕ):ℝ:=2*((n:ℝ)+2)/Gamma ((n:ℝ)+3)

theorem normalized_primary_residue(g h:ℝ)(n:ℕ):Tendsto (fun S:ℝ=>(2-S)*normalizedAmplitude g h n S) (𝓝[<] 2)
 (𝓝 (normalizedCubicProduct g h n*residueRatio n)):=by
 have E:normalizedCubicProduct g h n*residueRatio n=ampFactor g h n*(π^2/(16*(((n:ℝ)+3)-1)*Gamma ((n:ℝ)+3))) :=by
  rw [actual_cubic_product,residueRatio,factor_read,show (n:ℝ)+3-1=(n:ℝ)+2 by ring]
  have H:0<(n:ℝ)+2:=by positivity
  field_simp [pi_ne_zero,H.ne',(Gamma_pos_of_pos (show 0<(n:ℝ)+3 by positivity)).ne'] <;>ring
 rw [E]
 have H:∀ᶠ S:ℝ in 𝓝[<] (2:ℝ),(2-S)*normalizedAmplitude g h n S=ampFactor g h n*((2-S)*bareTotal ((n:ℝ)+3) S):=by
  exact Eventually.of_forall (fun S=>by unfold normalizedAmplitude;ring)
 exact ((true_primary_residue (p:=(n:ℝ)+3) (by linarith [Nat.cast_nonneg (α:=ℝ) n])).const_mul _).congr' (H.mono fun _ h=>h.symm)

def unitWittenHarmonic(N n:ℕ)(a b:Six)(F:P)(x y z:E4):ℂ:=
 let d:=pairCharges n
 ((2*prefactor N*cubicVertex d*(∫Z,threeDensity d x y z Z ∂halfSpace 4)/
 sqrt (twoStrength N d.k₁*twoStrength N d.k₂*twoStrength N d.k₃):ℝ):ℂ)*pair2Source (n+1) a b F

theorem actual_harmonic_vertex{N:ℕ}(hN:0<N)(n:ℕ)(a b:Six)(F:P)(ha:scalar a a=0)(hb:scalar b b=0)(HF:F.IsHomogeneous 2)(L:lap F=0)
 {x y z:E4}(xy:x≠y)(yz:y≠z)(xz:x≠z):
 unitWittenHarmonic N n a b F x y z=
 ((sqrt 2*((n:ℝ)+3)/N*angularShape (pairCharges n).data x y z:ℝ):ℂ)*scalar a b^(n+2)*
 (Gaussian.inner (slot 0 (bar a) (bar b)) F/2):=by
 let d:=pairCharges n
 let B:=sqrt (twoStrength N d.k₁*twoStrength N d.k₂*twoStrength N d.k₃)
 have A:pair2Source (n+1) a b F=(sphereTriple d.p d.q d.r:ℂ)*scalar a b^(n+2)*Gaussian.inner (slot 0 (bar a) (bar b)) F/2:=by
  rw [actual_pair2_covector _ _ _ _ ha hb HF L]
  change _=(sphereTriple (n+2) 1 1:ℂ)*scalar a b^(n+2)*Gaussian.inner (slot 0 (bar a) (bar b)) F/2
  rw [←actual_source_scale (n+1)];ring
 unfold unitWittenHarmonic;dsimp only
 rw [(actual_contact d xy yz xz).2,A]
 calc
  _=((threeStrength N d/B*angularShape d.data x y z:ℝ):ℂ)*scalar a b^(n+2)*(Gaussian.inner (slot 0 (bar a) (bar b)) F/2):=by
   unfold threeStrength;push_cast;ring
  _=_:=by unfold B d;rw [unit_three hN,pair_sites,sqrt_mul (by norm_num:0≤(2:ℝ)),sqrt_sq (by positivity:0≤(n:ℝ)+3)]

def leftCovector(N:ℕ)(a b:Six):P:=C (conj (((sqrt 2*3/(N:ℝ):ℝ):ℂ)*scalar a b^2))*slot 0 (bar a) (bar b)
def rightCovector(N n:ℕ)(c e:Six):P:=C (((sqrt 2*((n:ℝ)+3)/N:ℝ):ℂ)*scalar c e^(n+2))*slot 0 c e

def sewn(N n:ℕ)(a b c e:Six):ℂ:=(((sqrt 2*3/(N:ℝ))*(sqrt 2*((n:ℝ)+3)/N):ℝ):ℂ)*scalar a b^2*scalar c e^(n+2)*exchangeTensor 0 a b c e

theorem measured_sewn_metric(N n:ℕ)(a b c e:Six)(hb:scalar b b=0)(he:scalar e e=0):
 Gaussian.inner (leftCovector N a b) (rightCovector N n c e)/2=sewn N n a b c e:=by
 rw [leftCovector,rightCovector,scale_left,scale_right,Complex.conj_conj,physical_sewing 0 a b c e hb he]
 unfold sewn;push_cast;norm_num;ring

def physicalResidue(N n:ℕ)(a b c e:Six):ℂ:=(residueRatio n:ℂ)*sewn N n a b c e

theorem selected_3333_primary_residue{N:ℕ}(hN:0<N):
 physicalResidue N 0 AdS5CFT4.Protected.MixedExchange.em AdS5CFT4.Protected.MixedExchange.ep
 AdS5CFT4.Protected.MixedExchange.ep AdS5CFT4.Protected.MixedExchange.em=12/(N:ℂ)^2:=by
 unfold physicalResidue sewn residueRatio
 have E:exchangeTensor 0 AdS5CFT4.Protected.MixedExchange.em AdS5CFT4.Protected.MixedExchange.ep AdS5CFT4.Protected.MixedExchange.ep AdS5CFT4.Protected.MixedExchange.em=1/3:=by
  simp only [exchangeTensor,AdS5CFT4.Protected.MixedExchange.tests.1,AdS5CFT4.Protected.MixedExchange.tests.2.1,AdS5CFT4.Protected.MixedExchange.tests.2.2.1,AdS5CFT4.Protected.MixedExchange.tests.2.2.2]
  norm_num
 rw [E,AdS5CFT4.Protected.MixedExchange.tests.2.2.2,AdS5CFT4.Protected.MixedExchange.tests.2.2.1]
 norm_num [Gamma_nat_eq_factorial]
 push_cast
 have H:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
 have S:((sqrt (2:ℝ):ℂ)^2)=2:=by exact_mod_cast Real.sq_sqrt (by norm_num:0≤(2:ℝ))
 field_simp [H];ring_nf;rw [S];norm_num

#print axioms normalized_primary_residue
#print axioms actual_harmonic_vertex
#print axioms measured_sewn_metric
#print axioms selected_3333_primary_residue
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33BF
