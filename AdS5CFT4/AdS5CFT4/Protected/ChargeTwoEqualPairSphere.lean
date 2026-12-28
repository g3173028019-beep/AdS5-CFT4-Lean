import AdS5CFT4.Protected.ChargeFourPairSphere
import AdS5CFT4.Protected.MixedBFEqualPairAngular

/-! Actual equal-pair pp→2 spherical source for charge p≥3, extending
previous one-small-external (2,p,p) sources. The rank-four Laplacian
computation is reused mathematically for the extra trace reduction;
the rank-two trace subtraction remains the measured SO(6) metric. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.ChargeTwoEqual
open KK.Polarization RoundFive MvPolynomial Finset MeasureTheory
open RoundFive.GeneralMoment AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate
open ChargeFour (pairPoly pairFactor mark2 pair_poly_read pair_poly_hom actual_pair_lap lap_mark4 real_pair_factor)

def pair2Source(k:ℕ)(u v:Six)(F:P):ℂ:=∫s:S,harmonic u s^(k+2)*harmonic v s^(k+2)*eval (real6 s) F ∂angular

lemma lapIter_comm_lap(k:ℕ)(F:P):lapIter (k+1) F=lap (lapIter k F):=by
 induction k generalizing F with
 | zero=>rfl
 | succ k IH=>rw [lapIter_succ,IH,lapIter_succ]

theorem actual_pair2_lap(k:ℕ)(u v:Six)(hu:scalar u u=0)(hv:scalar v v=0):
 lapIter (k+1) (pairPoly k u v)=C (8*pairFactor k*(conj (scalar u v))^(k+1))*mark2 (bar u) (bar v):=by
 rw [lapIter_comm_lap,actual_pair_lap k u v hu hv,C_mul',map_smul,lap_mark4 _ _ (bar_null hu) (bar_null hv),←C_mul',←mul_assoc,←map_mul,barScalar,pow_succ]
 congr 1;ring

def sourceScale(k:ℕ):ℂ:=(harmonicScale (2+(k+1)):ℂ)/((2:ℂ)^(k+1)*((k+1).factorial:ℂ))*(8*pairFactor k)

lemma source_scale_real(k:ℕ):conj (sourceScale k)=sourceScale k:=by
 unfold sourceScale
 simp only [map_mul,map_pow,map_div₀,map_ofNat,map_natCast,Complex.conj_ofReal,real_pair_factor]

lemma source_factor_pref(k:ℕ):conj ((harmonicScale (2+(k+1)):ℂ)/((2:ℂ)^(k+1)*((k+1).factorial:ℂ)))=
 (harmonicScale (2+(k+1)):ℂ)/((2:ℂ)^(k+1)*((k+1).factorial:ℂ)):=by
 simp only [map_mul,map_pow,map_div₀,map_ofNat,map_natCast,Complex.conj_ofReal]

/-- Original pp source against every degree-two harmonic test. -/
theorem actual_pair2_covector(k:ℕ)(u v:Six)(F:P)(hu:scalar u u=0)(hv:scalar v v=0)(HF:F.IsHomogeneous 2)(L:lap F=0):
 pair2Source k u v F=sourceScale k*(scalar u v)^(k+1)*Gaussian.inner (slot 0 (bar u) (bar v)) F:=by
 have H:=congrArg conj (measured_raised_all 2 (k+1) F (pairPoly k u v) HF (by convert pair_poly_hom k u v using 1 <;>omega) L)
 rw [←integral_conj,map_mul,source_factor_pref,inner_conj,actual_pair2_lap k u v hu hv,scale_left,map_mul,map_mul,real_pair_factor,map_pow,Complex.conj_conj] at H
 have C:conj (8:ℂ)=8:=by rw [←Complex.ofReal_ofNat,Complex.conj_ofReal]
 rw [C,show mark2 (bar u) (bar v)=mark 0 (bar u) (bar v) by simp [mark2,mark],mark_pair 0 u v F L] at H
 simp only [map_mul,Complex.conj_conj,pair_poly_read] at H
 unfold pair2Source sourceScale
 have E(s:S):harmonic u s^(k+2)*harmonic v s^(k+2)*eval (real6 s) F=eval (real6 s) F*(harmonic u s^(k+2)*harmonic v s^(k+2)):=by ring
 simp_rw [E]
 rw [H];ring

lemma actual_source_scale(k:ℕ):sourceScale k*2=(sphereTriple (k+1) 1 1:ℂ):=by
 unfold sourceScale harmonicScale pairFactor sphereTriple magnitude
 push_cast
 rw [show 2+(k+1)=k+3 by omega,show k+1+1=k+2 by omega,show k+3+2=k+5 by omega]
 norm_num [pow_succ (2:ℂ) k,show (2:ℕ).factorial=2 by decide]
 have A:((k+1).factorial:ℂ)≠0:=by positivity
 have B:((k+5).factorial:ℂ)≠0:=by positivity
 field_simp [A,B,pow_ne_zero _ (by norm_num:(2:ℂ)≠0)] <;>ring

#print axioms actual_pair2_lap
#print axioms actual_pair2_covector
#print axioms actual_source_scale
end AdS5CFT4.Protected.MixedExchange.ChargeTwoEqual
