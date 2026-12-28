import AdS5CFT4.Localization.CurvatureNotebookBesselTail
import AdS5CFT4.Perturbative.QSCSmallSpinLaurentBessel
/-! All-coupling asymmetric Laurent generator from actual absolutely
convergent double exponential series. The generic triangular
index proof in QSCSmallSpinLaurentBessel is reused by an exact
positive rescaling, not a small-spin physical identification. -/
noncomputable section
open Complex Real Set Filter
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Perturbative.QSC.SmallSpin
open AdS5CFT4.Localization.WilsonZeros
open AdS5CFT4.Localization.DefectBPS

def positiveMode(a b:ℝ)(n:ℕ):ℂ:=((a^n*shiftBessel n (a*b):ℝ):ℂ)
def negativeMode(a b:ℝ)(n:ℕ):ℂ:=((b^n*shiftBessel n (a*b):ℝ):ℂ)
def scaled(a b:ℝ)(z:ℂ):ℂ:=((a/Real.sqrt (a*b)):ℝ)*z

lemma sqrt_prod_pos {a b:ℝ}(A:0<a)(B:0<b):0<Real.sqrt (a*b):=Real.sqrt_pos.mpr (mul_pos A B)
lemma scaled_ne {a b:ℝ}{z:ℂ}(A:0<a)(B:0<b)(Z:z≠0):scaled a b z≠0:=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos A (sqrt_prod_pos A B)).ne') Z

lemma Icoeff_shift(c:ℝ)(n:ℕ)(C:0<c):Icoeff c n=(c:ℂ)^n*(shiftBessel n (c^2):ℂ):=by
  rw [Icoeff_series c n C]
  unfold shiftBessel
  rw [Complex.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro k
  unfold shiftTerm
  push_cast
  rw [pow_mul]

lemma positive_scaled {a b:ℝ}(A:0<a)(B:0<b)(z:ℂ)(n:ℕ):
    Icoeff (Real.sqrt (a*b)) n*(scaled a b z)^n=positiveMode a b n*z^n:=by
  rw [Icoeff_shift _ _ (sqrt_prod_pos A B),Real.sq_sqrt (mul_pos A B).le]
  unfold positiveMode scaled
  push_cast
  rw [mul_pow]
  have C:((Real.sqrt (a*b):ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sqrt_prod_pos A B).ne'
  rw [show ((Real.sqrt (a*b):ℂ))^n*(shiftBessel n (a*b):ℂ)*(((a:ℂ)/(Real.sqrt (a*b):ℂ))^n*z^n)=
    ((Real.sqrt (a*b):ℂ)*((a:ℂ)/(Real.sqrt (a*b):ℂ)))^n*(shiftBessel n (a*b):ℂ)*z^n by rw [mul_pow];ring]
  field_simp [C]

lemma negative_scaled {a b:ℝ}(A:0<a)(B:0<b)(z:ℂ)(Z:z≠0)(n:ℕ):
    Icoeff (Real.sqrt (a*b)) n*((scaled a b z)⁻¹)^n=negativeMode a b n*(z⁻¹)^n:=by
  rw [Icoeff_shift _ _ (sqrt_prod_pos A B),Real.sq_sqrt (mul_pos A B).le]
  unfold negativeMode scaled
  push_cast
  have C:((Real.sqrt (a*b):ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sqrt_prod_pos A B).ne'
  have Aa:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr A.ne'
  have E:((Real.sqrt (a*b):ℂ))*(((a:ℂ)/(Real.sqrt (a*b):ℂ))*z)⁻¹=(b:ℂ)*z⁻¹:=by
    field_simp [C,Aa,Z]
    rw [show (Real.sqrt (a*b):ℂ)^2=(a:ℂ)*(b:ℂ) by rw [←Complex.ofReal_pow,Real.sq_sqrt (mul_pos A B).le];push_cast;ring] <;> ring
  rw [show ((Real.sqrt (a*b):ℂ))^n*(shiftBessel n (a*b):ℂ)*((((a:ℂ)/(Real.sqrt (a*b):ℂ))*z)⁻¹)^n=
      ((Real.sqrt (a*b):ℂ)*(((a:ℂ)/(Real.sqrt (a*b):ℂ))*z)⁻¹)^n*(shiftBessel n (a*b):ℂ) by rw [mul_pow];ring,
    E,mul_pow]
  ring

lemma positive_asym_abs {a b:ℝ}(A:0<a)(B:0<b){z:ℂ}(Z:z≠0):
    Summable (fun n:ℕ=>‖positiveMode a b n*z^n‖):=by
  simpa only [positive_scaled A B z] using positive_abs (Real.sqrt (a*b)) (scaled a b z) (sqrt_prod_pos A B) (scaled_ne A B Z)
lemma negative_asym_abs {a b:ℝ}(A:0<a)(B:0<b){z:ℂ}(Z:z≠0):
    Summable (fun n:ℕ=>‖negativeMode a b (n+1)*(z⁻¹)^(n+1)‖):=by
  simpa only [negative_scaled A B z Z] using negative_abs (Real.sqrt (a*b)) (scaled a b z)
    (sqrt_prod_pos A B) (scaled_ne A B Z)

theorem actual_asymmetric_laurent {a b:ℝ}(A:0<a)(B:0<b){z:ℂ}(Z:z≠0):
    Complex.exp ((a:ℂ)*z+(b:ℂ)*z⁻¹)=
      (∑'n:ℕ,positiveMode a b n*z^n)+(∑'n:ℕ,negativeMode a b (n+1)*(z⁻¹)^(n+1)):=by
  have C:((Real.sqrt (a*b):ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sqrt_prod_pos A B).ne'
  have Aa:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr A.ne'
  have E:((Real.sqrt (a*b):ℂ))*(scaled a b z+(scaled a b z)⁻¹)=
    (a:ℂ)*z+(b:ℂ)*z⁻¹:=by
    unfold scaled
    push_cast
    field_simp [C,Aa,Z]
    rw [show (Real.sqrt (a*b):ℂ)^2=(a:ℂ)*(b:ℂ) by rw [←Complex.ofReal_pow,Real.sq_sqrt (mul_pos A B).le];push_cast;ring]
    ring
  have H:=laurent_generation (Real.sqrt (a*b)) (scaled a b z) (sqrt_prod_pos A B) (scaled_ne A B Z)
  rw [E] at H
  simpa only [positive_scaled A B z,negative_scaled A B z Z] using H

#print axioms actual_asymmetric_laurent
end AdS5CFT4.Localization.CurvatureNotebookBessel
