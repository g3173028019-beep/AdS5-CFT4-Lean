import AdS5CFT4.Protected.HiddenTenMixedEulerJet
/-! Genuine absolute-integral convergence of the unequal Beta
Taylor coefficients, including the two asymmetric shifted
branches of 3333.  The denominator order k+1 and summed exponents are arbitrary
positive integers; the original order-five wrapper is preserved. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.ThreeRow
open Real MeasureTheory
open AdS5CFT4.SUSY.Hahn

def genericTerm(k i j m:ℕ)(z x:ℝ):ℝ:=bin k m*z^m*density (i+m) j x
def genericCoef(k i j m:ℕ):ℝ:=bin k m*mass (i+m) j

lemma generic_term_integral(k i j m:ℕ)(I:0 < i)(J:0 < j)(z:ℝ):
 (∫x,genericTerm k i j m z x)=z^m*genericCoef k i j m:=by
 unfold genericTerm genericCoef
 rw [integral_const_mul,density_mass (by omega) J];ring

lemma generic_point(k i j:ℕ){z:ℝ}(Z:0≤z)(D:z<1)(x:ℝ):
 HasSum (fun m=>genericTerm k i j m z x) (unequalEuler i j (k+1) (1-z) x):=by
 have X:‖z*sigmoid x‖<1:=by
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg Z (sigmoid_nonneg x))]
  exact lt_of_le_of_lt (mul_le_of_le_one_right Z (sigmoid_le_one x)) D
 have H:=(hasSum_choose_mul_geometric_of_norm_lt_one k X).mul_left (density i j x)
 unfold unequalEuler denom
 rw [show 1-(1-z)=z by ring,div_eq_mul_one_div]
 apply H.congr_fun;intro m
 unfold genericTerm density bin;rw [mul_pow,pow_add];ring

theorem generic_series(k i j:ℕ)(I:0 < i)(J:0 < j){z:ℝ}(Z:0≤z)(D:z<1):
 HasSum (fun m=>z^m*genericCoef k i j m) (∫x,unequalEuler i j (k+1) (1-z) x):=by
 have Q:‖z‖<1:=by rwa [Real.norm_eq_abs,abs_of_nonneg Z]
 have S:=((hasSum_choose_mul_geometric_of_norm_lt_one k Q).summable.mul_right (mass i j))
 have Bound(m:ℕ):mass (i+m) j ≤ mass i j:=by
  rw [←density_mass (i:=i+m) (j:=j) (by omega) J,←density_mass I J]
  apply integral_mono (density_int (by omega) J) (density_int I J)
  intro x;unfold density;rw [pow_add]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sub_nonneg.mpr (sigmoid_le_one x)) _)
  exact mul_le_of_le_one_right (pow_nonneg (sigmoid_nonneg x) _) (pow_le_one₀ (sigmoid_nonneg x) (sigmoid_le_one x))
 have K:Summable (fun m:ℕ=>∫x,‖genericTerm k i j m z x‖):=by
  apply Summable.of_nonneg_of_le (fun m=>integral_nonneg (fun _=>norm_nonneg _)) _ S
  intro m
  have P(x:ℝ):0≤genericTerm k i j m z x:=by unfold genericTerm bin;positivity [density_pos (i+m) j x]
  simp only [Real.norm_eq_abs,abs_of_nonneg (P _),generic_term_integral k i j m I J]
  unfold genericCoef
  rw [←mul_assoc,mul_comm (z^m)]
  exact mul_le_mul_of_nonneg_left (Bound m) (by unfold bin;positivity)
 have T:=hasSum_integral_of_summable_integral_norm
  (fun m=>(density_int (i:=i+m) (j:=j) (by omega) J).const_mul (bin k m*z^m)) K
 change HasSum (fun m=>∫x,genericTerm k i j m z x) (∫x,∑'m,genericTerm k i j m z x) at T
 simp_rw [(generic_point k i j Z D _).tsum_eq,generic_term_integral k i j _ I J] at T
 exact T

def unequalTerm(i j m:ℕ)(z x:ℝ):ℝ:=genericTerm 4 i j m z x
def unequalCoef(i j m:ℕ):ℝ:=bin 4 m*mass (i+m) j
theorem unequal_series(i j:ℕ)(I:0 < i)(J:0 < j){z:ℝ}(Z:0≤z)(D:z<1):
 HasSum (fun m=>z^m*unequalCoef i j m) (∫x,unequalEuler i j 5 (1-z) x):=
  generic_series 4 i j I J Z D

#print axioms generic_series
#print axioms unequal_series
end AdS5CFT4.Protected.HiddenTen.ThreeRow
