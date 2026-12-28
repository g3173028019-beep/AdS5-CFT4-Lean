import AdS5CFT4.Protected.SL2IdenticalSpinSpacetime

/-! Absolute normalization of the actual even-spin R-charge-two
SL(2) primary in arbitrary same-charge protected external state.
The external color tree Gram is taken to one, so the physical
external two-point coefficient is κ^p; the short tensor norm is
the *two* identical Wick contractions with z·I·zbar=2. We retain
the explicit harmless phase on the Euclidean derivative seed. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.Identical
open HighSpin MvPolynomial Finset Complex RoundFive OneBridge ThreeEdgeAngular
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open AdS5CFT4.Gauge
open scoped Classical ComplexConjugate
variable {N:ℕ}

def rawNumerator(p m:ℕ)(κ:ℂ):ℂ:=
 2*(p:ℂ)*κ^(p+1)*I^(2*m)*(-2:ℂ)^(2*m)*((2*m).factorial:ℂ)
def threeMag(p s:ℕ)(κ:ℝ):ℝ:=2*(p:ℝ)*κ^(p+1)*(2:ℝ)^s*(s.factorial:ℝ)
def longTwo(p:ℕ)(κ:ℝ):ℝ:=κ^p

lemma raw_numerator_norm(p m:ℕ){κ:ℝ}(hκ:0≤κ):‖rawNumerator p m (κ:ℂ)‖=threeMag p (2*m) κ:=by
 unfold rawNumerator threeMag
 simp only [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hκ,Complex.norm_I,one_pow,mul_one,Complex.norm_ofNat,norm_neg]

theorem normalized_source_profile(hN:0<N){p:ℕ}(hp:2≤p)(F G:Col N)(h:F.IsHomogeneous p)(c:centerDeriv F=0)
 (w a b:Six)(m:ℕ)(t₁ t₂:ℝ)(h₁:t₁≠0)(h₂:t₂≠0)(x₁ x₂:Point)(κ q:ℂ)(hq:q≠0)(hq₁:distanceQ t₁ x₁≠0)(hq₂:distanceQ t₂ x₂≠0):
 actualSpinOPE p m F G w a b t₁ t₂ h₁ h₂ x₁ x₂ κ q=
 rawNumerator p m κ*scalar w b*scalar a w*(scalar a b)^(p-1)*Gaussian.inner F G*
 (sourceFactor t₂ x₂-sourceFactor t₁ x₁)^(2*m)/(distanceQ t₁ x₁*distanceQ t₂ x₂*q^(p-1)):=by
 rw [actual_spin_threepoint hN F G h c,rawNumerator,div_pow]
 have A:κ^(p-2)*κ^3=κ^(p+1):=by rw [←pow_add,show p-2+3=p+1 by omega]
 have B:q^(p-2)*q=q^(p-1):=by rw [←pow_succ,show p-2+1=p-1 by omega]
 rw [←A,←B]
 field_simp [hq,hq₁,hq₂]

def normalizedSpinSquare(d p s:ℕ)(κ:ℝ):ℝ:=
 (threeMag p s κ)^2/((longTwo p κ)^2*tensorNorm d s κ)

theorem actual_normalized_SL2_OPE(d p s:ℕ)(hd:0<d){κ:ℝ}(hk:0<κ):
 normalizedSpinSquare d p s κ=2^(s+1)*(p:ℝ)^2/((d:ℝ)*((2*s).choose s:ℝ)):=by
 unfold normalizedSpinSquare threeMag longTwo
 rw [tensorNorm_read]
 have E:((2*s).choose s:ℝ)*(s.factorial:ℝ)^2=((2*s).factorial:ℝ):=by
  have H:=Nat.choose_mul_factorial_mul_factorial (n:=2*s) (k:=s) (by omega)
  rw [show 2*s-s=s by omega,Nat.mul_assoc,←pow_two] at H
  exact_mod_cast H
 have D:(d:ℝ)≠0:=by exact_mod_cast hd.ne'
 have Z:((2*s).choose s:ℝ)≠0:=by exact_mod_cast (Nat.choose_pos (by omega:s≤2*s)).ne'
 rw [←E,pow_succ,pow_succ]
 field_simp [D,Z,hk.ne']
 ring

#print axioms raw_numerator_norm
#print axioms normalized_source_profile
#print axioms actual_normalized_SL2_OPE
end AdS5CFT4.Protected.HighSpin.Identical
