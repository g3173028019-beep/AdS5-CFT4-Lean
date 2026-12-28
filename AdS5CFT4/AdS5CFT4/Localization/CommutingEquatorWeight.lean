import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.Ring.GeomSum
/-! # Actual finite-length phase selection in the frozen equator model
For two equatorial eigenvalues of exactly equal radius, the squared
coherent sum of powers in a two-impurity wavefunction is a finite
Dirichlet sum squared. Normalize with genuine Haar probability on
the phase circle; the weighted mean-square chord from the selected
phase is exactly 2/J (J positive number of summands). Thus the
angle readout is sharply selected at fixed coupling. This is the
frozen uniform equator, not the full interacting two-particle
eigenvalue measure, and it does not justify the BMN double scaling:
the oscillator becomes J-dependent when λ grows like J².
-/
noncomputable section
open MeasureTheory Set Filter Finset Complex
open scoped ComplexConjugate Topology
namespace AdS5CFT4.Localization.CommutingEquatorWeight
abbrev C := AddCircle (1:ℝ)
local instance : Fact (0<(1:ℝ)):=⟨by norm_num⟩
abbrev μ : Measure C := AddCircle.haarAddCircle
def F(n:ℤ)(t:C):ℂ:=AddCircle.fourier n t
def z(t:C):ℂ:=F 1 t
def D(J:ℕ)(t:C):ℂ:=∑k∈range J,F k t
def density(J:ℕ)(t:C):ℝ:=Complex.normSq (D J t)/J
def gap(t:C):ℝ:=Complex.normSq (1-z t)
theorem Fcont(n:ℤ):Continuous (F n):=(AddCircle.fourier n).continuous
theorem Dcont(J:ℕ):Continuous (D J):=
  continuous_finsetSum _ (fun k _↦Fcont k)
theorem density_ct(J:ℕ):Continuous (density J):=
  (Complex.continuous_normSq.comp (Dcont J)).div_const _
theorem gap_ct:Continuous gap:=
  Complex.continuous_normSq.comp (continuous_const.sub (Fcont 1))
theorem density_nn(J:ℕ)(t:C):0≤density J t:=by unfold density;exact div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)

theorem character_integral(n:ℤ):(∫t:C,F n t ∂μ)=if n=0 then 1 else 0:=by
  have E:=congrFun (AddCircle.fourierCoeff_fourier (T:=1) n) 0
  by_cases Z:n=0
  · simpa [AddCircle.fourierCoeff,AddCircle.fourier_zero,Pi.single_apply,F,Z] using E
  · simpa [AddCircle.fourierCoeff,AddCircle.fourier_zero,Pi.single_apply,F,Z,Ne.symm Z] using E

theorem characters_mul_conj(m n:ℤ)(t:C):F m t*conj (F n t)=F (m-n) t:=
  (AddCircle.fourier_sub (T:=1) (m:=m) (n:=n) (x:=t)).symm
theorem sum_sq(J:ℕ)(t:C):
    (Complex.normSq (D J t):ℂ)=∑a∈range J,∑b∈range J,F ((a:ℤ)-b) t:=by
  rw [←Complex.mul_conj,D,map_sum,sum_mul]
  simp_rw [mul_sum,characters_mul_conj]
theorem mass(J:ℕ):(∫t:C,Complex.normSq (D J t) ∂μ)=J:=by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  simp_rw [sum_sq]
  have H(i:ℕ):Integrable (fun t:C ↦∑j∈range J,F ((i:ℤ)-(j:ℤ)) t) μ:=
    (continuous_finsetSum (range J) (fun (j:ℕ) _↦Fcont ((i:ℤ)-(j:ℤ)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum (range J) (fun i _↦H i)]
  have B(i j:ℕ):Integrable (F ((i:ℤ)-(j:ℤ))) μ:=
    (Fcont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [integral_finsetSum (range J) (fun j _↦B _ j),character_integral,sub_eq_zero,Nat.cast_inj]
  simp
  rw [Finset.filter_true_of_mem (fun x hx ↦Finset.mem_range.mp hx),Finset.card_range]
theorem density_mass{J:ℕ}(J0:0<J):(∫t:C,density J t ∂μ)=1:=by
  unfold density
  rw [integral_div,mass,div_self (by positivity: (J:ℝ)≠0)]

theorem Fpow(n:ℕ)(t:C):F n t=(z t)^n:=by
  induction n with
  | zero => simp [F,z,AddCircle.fourier_zero]
  | succ n ih =>
    simp only [Nat.cast_succ,F,AddCircle.fourier_add,pow_succ,z] at *
    rw [ih]
theorem telescoping(J:ℕ)(t:C):D J t*(1-z t)=1-F J t:=by
  unfold D
  simp_rw [Fpow]
  exact geom_sum_mul_neg (z t) J
theorem pair_sq(J:ℕ)(t:C):
    (Complex.normSq (1-F J t):ℂ)=2-F J t-F (-(J:ℤ)) t:=by
  rw [←Complex.mul_conj,map_sub,map_one,←show F (-(J:ℤ)) t=conj (F J t) from AddCircle.fourier_neg]
  have E:F J t*F (-(J:ℤ)) t=1:=by simp only [F,←AddCircle.fourier_add,add_neg_cancel,AddCircle.fourier_zero]
  linear_combination E
theorem pair_mass{J:ℕ}(J0:0<J):(∫t:C,Complex.normSq (1-F J t) ∂μ)=2:=by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  simp_rw [pair_sq]
  have H(n:ℤ):Integrable (F n) μ:=(Fcont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have U:Integrable (fun _ : C↦(2:ℂ)) μ:=integrable_const _
  have V:Integrable (fun t:C↦(2:ℂ)-F J t) μ:=U.sub (H J)
  rw [integral_sub V (H (-(J:ℤ))),integral_sub U (H J),character_integral,character_integral]
  norm_num [show (J:ℤ)≠0 by exact_mod_cast J0.ne',integral_const,J0.ne']
theorem actual_chord_moment{J:ℕ}(J0:0<J):(∫t:C,gap t*density J t ∂μ)=2/(J:ℝ):=by
  have E(t:C):gap t*density J t=Complex.normSq (1-F J t)/J:=by
    unfold gap density
    rw [←mul_div_assoc,mul_comm (Complex.normSq (1-z t)),←Complex.normSq_mul,telescoping]
  simp_rw [E,integral_div,pair_mass J0]
theorem fixed_angle_concentration{J:ℕ}(J0:0<J){ε:ℝ}(E:0<ε):
    (∫t in {t:C | ε≤gap t},density J t ∂μ)≤2/(ε*J):=by
  have M:MeasurableSet {t:C | ε≤gap t}:=measurableSet_le measurable_const gap_ct.measurable
  have H:Integrable (density J) μ:=(density_ct J).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have K:Integrable (fun t:C↦gap t*density J t) μ:=
    (gap_ct.mul (density_ct J)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have P:(∫t in {t:C | ε≤gap t},ε*density J t ∂μ)≤∫t:C,gap t*density J t ∂μ:=by
    calc
      _ ≤ ∫t in {t:C | ε≤gap t},gap t*density J t ∂μ:=by
        apply setIntegral_mono_on (H.const_mul _).integrableOn K.integrableOn M
        intro t ht;exact mul_le_mul_of_nonneg_right ht (density_nn _ _)
      _ ≤ _ :=setIntegral_le_integral K (Eventually.of_forall (fun t ↦mul_nonneg (Complex.normSq_nonneg _) (density_nn _ _)))
  rw [integral_const_mul,actual_chord_moment J0] at P
  apply (le_div_iff₀ (mul_pos E (by exact_mod_cast J0))).2
  have Q: ε*(∫t in {t:C | ε≤gap t},density J t ∂μ)≤2/(J:ℝ):=P
  have R:ε*(∫t in {t:C | ε≤gap t},density J t ∂μ)*(J:ℝ)≤2:=
    (le_div_iff₀ (by exact_mod_cast J0)).1 Q
  nlinarith
#print axioms density_mass
#print axioms actual_chord_moment
#print axioms fixed_angle_concentration
end AdS5CFT4.Localization.CommutingEquatorWeight
