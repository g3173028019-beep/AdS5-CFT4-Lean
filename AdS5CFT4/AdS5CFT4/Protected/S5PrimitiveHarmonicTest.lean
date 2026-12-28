import AdS5CFT4.Protected.S5FinitePoissonLimit
import AdS5CFT4.Protected.S5PoissonHarmonicTest

/-! The true primitive projected angular Poisson kernel tests every
surviving degree J≥2, and annihilates the degrees zero and one.
Its weak point limit therefore acts on the protected primitive sector,
not on arbitrary unprojected scalar functions on the sphere. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet.Poisson
open Complex MeasureTheory Filter RoundFive KK.Polarization RoundFive.GeneralMoment TenGreen.Zonal MvPolynomial
open scoped Topology ComplexConjugate

lemma lower_real(s t:S)(k:ℕ)(hk:k≤1):conj (projector s t k)=projector s t k:=by
 rcases k with _|k
 · have E:projector s t 0=((1/Real.pi^3:ℝ):ℂ):=by rw [lower_projector_zero];push_cast;ring
   rw [E,Complex.conj_ofReal]
 · have h:k=0:=by omega
   subst k
   have E:projector s t 1=((6*cosValue s t/Real.pi^3:ℝ):ℂ):=by rw [lower_projector_one];push_cast;ring
   rw [E,Complex.conj_ofReal]

theorem actual_primitive_test{r:ℝ}(hr:0<r)(h1:r<1)(s:S)(j:ℕ)(H:P)(HH:H.IsHomogeneous j)(HL:lap H=0):
 (∫t:S,primitiveKernel r s t*eval (real6 t) H ∂angular)=if 2≤j then (r:ℂ)^j*eval (real6 s) H else 0:=by
 have Hcont:Continuous (fun t:S=>eval (real6 t) H):=by simp_rw [←evalCF_at];exact (evalCF H).continuous
 have Kc:Continuous (fun t:S=>(kernel r s t:ℂ)):=by
  have C:Continuous (fun t:S=>cosValue s t):=by
   unfold cosValue
   simp_rw [←read_lin,←evalCF_at]
   exact Complex.continuous_re.comp (evalCF (lin (real6 s))).continuous
  unfold kernel
  have D(t:S):0<1-2*r*cosValue s t+r^2:=by
   have L:=le_of_abs_le (cos_bound s t)
   nlinarith [mul_nonneg hr.le (sub_nonneg.mpr L),sq_pos_of_pos (show 0<1-r by linarith)]
  fun_prop (disch:=first | positivity | exact fun t=>mul_ne_zero (pow_ne_zero _ Real.pi_ne_zero) (pow_ne_zero _ (D t).ne'))
 have L0:Integrable (fun t:S=>projector s t 0*eval (real6 t) H) angular:=((projector_continuous s 0).mul Hcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have L1:Integrable (fun t:S=>projector s t 1*eval (real6 t) H) angular:=((projector_continuous s 1).mul Hcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have LK:Integrable (fun t:S=>(kernel r s t:ℂ)*eval (real6 t) H) angular:=(Kc.mul Hcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have A0:=projector_all_degrees s 0 j H HH HL
 have A1:=projector_all_degrees s 1 j H HH HL
 simp_rw [lower_real _ _ _ (by norm_num:0≤1)] at A0
 simp_rw [lower_real _ _ _ (by norm_num:1≤1)] at A1
 unfold primitiveKernel
 simp_rw [sub_mul,mul_assoc]
 have I:Integrable (fun t:S=>(kernel r s t:ℂ)*eval (real6 t) H-projector s t 0*eval (real6 t) H) angular:=LK.sub L0
 rw [integral_sub I (L1.const_mul _),integral_sub LK L0,integral_const_mul,actual_harmonic_test hr h1 s j H HH HL,A0,A1]
 rcases j with _|j
 · simp
 · rcases j with _|j
   · simp
   · simp

#print axioms actual_primitive_test
end AdS5CFT4.Protected.S5Packet.Poisson
