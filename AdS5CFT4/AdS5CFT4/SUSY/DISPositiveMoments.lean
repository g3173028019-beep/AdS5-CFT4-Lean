import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! Actual Bjorken-x moments in the forward positive DIS channel.
Komargodski--Zhiboedov arXiv:1212.4103v2 (2.7),(2.10),(2.12):
μ_s=∫_0^1 x^(s−1) Im A dx. The base spin is taken even and large
enough for the physical dispersion relation; only its weighted
density needs to be integrable. No positivity of subtracted long-only
channels is assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.DIS
open MeasureTheory Set Filter
open scoped Topology

def bjorkenMeasure:Measure ℝ:=volume.restrict (Icc (0:ℝ) 1)
def weightedDensity(F:ℝ→ℝ)(s:ℕ)(x:ℝ):ℝ:=x^(s-1)*F x
def momentCell(w:ℝ→ℝ)(n:ℕ)(x:ℝ):ℝ:=x^(2*n)*w x
def measuredMoment(w:ℝ→ℝ)(n:ℕ):ℝ:=∫x,momentCell w n x ∂bjorkenMeasure
def rawMoment(F:ℝ→ℝ)(s:ℕ):ℝ:=∫x,x^(s-1)*F x ∂bjorkenMeasure

theorem actual_DIS_moment_read(F:ℝ→ℝ)(s n:ℕ)(S:0<s):
    measuredMoment (weightedDensity F s) n=rawMoment F (s+2*n):=by
  unfold measuredMoment rawMoment
  apply integral_congr_ae
  filter_upwards with x
  unfold momentCell weightedDensity
  rw [show s+2*n-1=(s-1)+2*n by omega,pow_add]
  ring

lemma actual_DIS_support:∀ᵐ x:ℝ ∂bjorkenMeasure,x∈Icc (0:ℝ) 1:=
  ae_restrict_mem measurableSet_Icc

lemma actual_DIS_density_nonneg(F:ℝ→ℝ)(s:ℕ)(P:∀ᵐ x ∂bjorkenMeasure,0≤F x):
    ∀ᵐ x ∂bjorkenMeasure,0≤weightedDensity F s x:=by
  filter_upwards [actual_DIS_support,P] with x hx hP
  exact mul_nonneg (pow_nonneg hx.1 _) hP

lemma actual_DIS_cell_integrable(w:ℝ→ℝ)(I:Integrable w bjorkenMeasure)(n:ℕ):
    Integrable (momentCell w n) bjorkenMeasure:=by
  unfold momentCell
  apply I.norm.mono' ((continuous_id.pow _).aestronglyMeasurable.mul I.aestronglyMeasurable)
  filter_upwards [actual_DIS_support] with x hx
  change ‖x^(2*n)*w x‖≤‖w x‖
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx.1 _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)

lemma actual_DIS_cell_nonneg(w:ℝ→ℝ)(P:∀ᵐ x ∂bjorkenMeasure,0≤w x)(n:ℕ):
    ∀ᵐ x ∂bjorkenMeasure,0≤momentCell w n x:=by
  filter_upwards [actual_DIS_support,P] with x hx hP
  exact mul_nonneg (pow_nonneg hx.1 _) hP

lemma actual_DIS_moment_nonneg(w:ℝ→ℝ)(P:∀ᵐ x ∂bjorkenMeasure,0≤w x)(n:ℕ):
    0≤measuredMoment w n:=integral_nonneg_of_ae (actual_DIS_cell_nonneg w P n)

theorem actual_DIS_moment_decrease(w:ℝ→ℝ)(I:Integrable w bjorkenMeasure)
    (P:∀ᵐ x ∂bjorkenMeasure,0≤w x)(n:ℕ):
    measuredMoment w (n+1)≤measuredMoment w n:=by
  unfold measuredMoment
  apply integral_mono_ae (actual_DIS_cell_integrable w I _) (actual_DIS_cell_integrable w I _)
  filter_upwards [actual_DIS_support,P] with x hx hP
  unfold momentCell
  rw [show 2*(n+1)=2*n+2 by omega,pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg hx.1 _) (pow_le_one₀ hx.1 hx.2)) hP

theorem actual_DIS_quadratic_form(w:ℝ→ℝ)(I:Integrable w bjorkenMeasure)
    (P:∀ᵐ x ∂bjorkenMeasure,0≤w x)(n:ℕ)(a:ℝ):
    0≤measuredMoment w (n+2)-2*a*measuredMoment w (n+1)+a^2*measuredMoment w n:=by
  have C (j:ℕ):Integrable (momentCell w j) bjorkenMeasure:=actual_DIS_cell_integrable w I j
  have E:(∫x,momentCell w n x*(x^2-a)^2 ∂bjorkenMeasure)=
      measuredMoment w (n+2)-2*a*measuredMoment w (n+1)+a^2*measuredMoment w n:=by
    calc
      _=∫x,(momentCell w (n+2) x-2*a*momentCell w (n+1) x+a^2*momentCell w n x) ∂bjorkenMeasure:=by
        apply integral_congr_ae
        filter_upwards with x
        unfold momentCell
        rw [show 2*(n+2)=2*n+4 by omega,show 2*(n+1)=2*n+2 by omega,pow_add,pow_add]
        ring
      _=_:=by
        have J:=integral_add ((C (n+2)).sub ((C (n+1)).const_mul (2*a))) ((C n).const_mul (a^2))
        simp only [Pi.sub_apply] at J
        rw [J]
        rw [integral_sub (C (n+2)) ((C (n+1)).const_mul (2*a))]
        simp only [integral_const_mul,measuredMoment]
  rw [←E]
  apply integral_nonneg_of_ae
  filter_upwards [actual_DIS_cell_nonneg w P n] with x hx
  exact mul_nonneg hx (sq_nonneg _)

theorem actual_DIS_moment_logconvex(w:ℝ→ℝ)(I:Integrable w bjorkenMeasure)
    (P:∀ᵐ x ∂bjorkenMeasure,0≤w x)(n:ℕ):
    measuredMoment w (n+1)^2≤measuredMoment w n*measuredMoment w (n+2):=by
  rcases eq_or_lt_of_le (actual_DIS_moment_nonneg w P n) with Z|H
  · have E:=actual_DIS_moment_decrease w I P n
    have F:=actual_DIS_moment_nonneg w P (n+1)
    have J:measuredMoment w (n+1)=0:=by linarith
    rw [←Z,J];norm_num
  · let a:=measuredMoment w (n+1)/measuredMoment w n
    have E:=actual_DIS_quadratic_form w I P n a
    have F:=mul_nonneg E H.le
    dsimp [a] at F
    have J:(measuredMoment w (n+2)-2*(measuredMoment w (n+1)/measuredMoment w n)*
      measuredMoment w (n+1)+(measuredMoment w (n+1)/measuredMoment w n)^2*measuredMoment w n)*measuredMoment w n=
      measuredMoment w n*measuredMoment w (n+2)-measuredMoment w (n+1)^2:=by
      field_simp [H.ne'];ring
    rw [J] at F
    exact sub_nonneg.mp F

#print axioms actual_DIS_moment_read
#print axioms actual_DIS_moment_decrease
#print axioms actual_DIS_moment_logconvex
end AdS5CFT4.SUSY.DIS
