import AdS5CFT4.Protected.MaxwellSourceMass
/-! # Genuine bosonic collective-center integral for the SU(2) one-instanton Konishi two-point

Alday–Korchemsky, arXiv:1605.06346, (2.17),(2.23)–(2.24) give the
eight-exact-mode Konishi profile and measure inputs. After sixteen
fermion modes are integrated, the size integral uses rho^7 times the
product of two sixth inverse denominators. We compute the leading
logarithm independently in fixed real dimension four, with a size cutoff
rather than continuing the number of dimensions.

Partition unity by the *sixth powers* of the two denominators. This
splits the actual integral into two equal contributions, and scaling
about one insertion yields a uniform integrable radial majorant without
assuming isolated instantons away from the insertions.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiInstanton
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten (E4 E)
open AdS5CFT4.Protected.Witten.MaxwellSource (scalar scalarL1 radial_mass)
open scoped Topology

def D (r : ℝ) (x : E4) : ℝ := r^2+‖x‖^2
def den (r : ℝ) (y x : E4) : ℝ := (D r x)^6+(D r (x-y))^6
def full (r : ℝ) (y x : E4) : ℝ := r^8/((D r x)^6*(D r (x-y))^6)
def half (r : ℝ) (y x : E4) : ℝ := r^8/((D r x)^6*den r y x)
def scaled (r : ℝ) (y u : E4) : ℝ := scalar 6 u/den r y (r • u)

theorem den_lower (r : ℝ) (y x : E4) :
    (‖y‖/2)^12≤den r y x := by
  have T : ‖y‖≤‖x‖+‖x-y‖ := by
    simpa [sub_sub_cancel, norm_sub_rev x y] using
      (norm_sub_le x (x-y))
  have h : ‖y‖/2≤‖x‖ ∨ ‖y‖/2≤‖x-y‖ := by
    by_contra e
    push_neg at e
    linarith
  rcases h with h|h
  · have P : (‖y‖/2)^2≤D r x := by
      unfold D
      nlinarith [pow_le_pow_left₀ (by positivity : 0≤‖y‖/2) h 2,sq_nonneg r]
    calc
      _ = ((‖y‖/2)^2)^6 := by ring
      _ ≤ (D r x)^6 := pow_le_pow_left₀ (by positivity) P _
      _ ≤ den r y x := by unfold den;exact le_add_of_nonneg_right (by unfold D;positivity)
  · have P : (‖y‖/2)^2≤D r (x-y) := by
      unfold D
      nlinarith [pow_le_pow_left₀ (by positivity : 0≤‖y‖/2) h 2,sq_nonneg r]
    calc
      _ = ((‖y‖/2)^2)^6 := by ring
      _ ≤ (D r (x-y))^6 := pow_le_pow_left₀ (by positivity) P _
      _ ≤ den r y x := by unfold den;exact le_add_of_nonneg_left (by unfold D;positivity)

theorem den_pos (r : ℝ) {y : E4} (hy : y≠0) (x : E4) :
    0<den r y x := (pow_pos (div_pos (norm_pos_iff.mpr hy) (by norm_num)) _).trans_le (den_lower r y x)

theorem scaled_bound (r : ℝ) {y : E4} (hy : y≠0) (u : E4) :
    ‖scaled r y u‖≤scalar 6 u*((‖y‖/2)^12)⁻¹ := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤scaled r y u from by unfold scaled;exact div_nonneg (by unfold scalar;positivity) (den_pos r hy _).le)]
  rw [scaled,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (den_lower r y _)) (by unfold scalar; positivity)

theorem scaled_integrable (r : ℝ) {y : E4} (hy : y≠0) : Integrable (scaled r y) := by
  apply ((scalarL1 6 (by norm_num)).mul_const (((‖y‖/2)^12)⁻¹)).mono'
    (by apply Measurable.aestronglyMeasurable;unfold scaled scalar den D;fun_prop)
  exact ae_of_all _ (scaled_bound r hy)

theorem scaled_eq {r : ℝ} (hr : 0<r) (y u : E4) :
    scaled r y u=r^4*half r y (r • u) := by
  have E : D r (r • u)=r^2*(1+‖u‖^2) := by
    rw [D,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    ring
  unfold scaled scalar half
  rw [E,mul_pow]
  have hD : den r y (r • u)≠0 := by
    unfold den D
    positivity
  field_simp [hr.ne',show 1+‖u‖^2≠0 by positivity,hD]
  <;> ring

theorem half_integrable {r : ℝ} (hr : 0<r) {y : E4} (hy : y≠0) : Integrable (half r y) := by
  apply (integrable_comp_smul_iff volume _ hr.ne').mp
  have h := (scaled_integrable r hy).const_mul (r^4)⁻¹
  apply h.congr
  filter_upwards with u
  rw [scaled_eq hr,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]

theorem part_mass {r : ℝ} (hr : 0<r) (y : E4) :
    (∫ u:E4,scaled r y u)=∫ x:E4,half r y x := by
  simp_rw [scaled_eq hr,integral_const_mul,Measure.integral_comp_smul_of_nonneg volume (half r y) r (hR:=hr.le)]
  have E : Module.finrank ℝ E4=4 := by simp [E4,E]
  rw [E,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]

theorem reflected (r : ℝ) (y x : E4) :
    half r y (y-x)=r^8/((D r (x-y))^6*den r y x) := by
  unfold half den D
  rw [norm_sub_rev y x, sub_sub_cancel_left]
  simp only [norm_neg]
  ring

theorem split_full {r : ℝ} (hr : 0<r) (y x : E4) :
    full r y x=half r y x+half r y (y-x) := by
  rw [reflected]
  unfold full half den
  have A : D r x≠0 := by unfold D;positivity
  have B : D r (x-y)≠0 := by unfold D;positivity
  have C : D r x^6+D r (x-y)^6≠0 := by unfold D;positivity
  field_simp [A,B,C] <;> ring

#print axioms den_lower
#print axioms scaled_integrable
end AdS5CFT4.Perturbative.KonishiInstanton
