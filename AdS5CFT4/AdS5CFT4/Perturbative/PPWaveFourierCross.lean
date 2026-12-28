import AdS5CFT4.Perturbative.PPWaveCircle

/-! # Distinct worldsheet Fourier pairs decouple under the genuine circle integral

Integer, nonzero and distinct absolute mode numbers matter: standing sine/cosine
components at equal absolute frequency may not be counted as new independent
oscillators. This computes the cross term in the quadratic worldsheet action. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPWave
open Real intervalIntegral
open scoped Interval
set_option linter.unusedSimpArgs false

theorem harmonic_mean_zero (k : ℤ) (h : k≠0) (a b : ℝ) :
    (∫ s in (0:ℝ)..2*π,harmonic k a b s)=0 := by
  have ne : (k:ℝ)≠0:=by exact_mod_cast h
  have C:=integral_comp_mul_left Real.cos (a:=0) (b:=2*π) ne
  have S:=integral_comp_mul_left Real.sin (a:=0) (b:=2*π) ne
  have sc : Real.sin ((k:ℝ)*(2*π))=0:=by simpa using Real.sin_add_int_mul_two_pi 0 k
  have cc : Real.cos ((k:ℝ)*(2*π))=1:=by simpa using Real.cos_add_int_mul_two_pi 0 k
  simp only [harmonic]
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
    integral_const_mul,integral_const_mul,C,S,integral_cos,integral_sin]
  simp [sc,cc]

theorem different_mode_gram (m n : ℕ) (hm : 0<m) (mn : m≠n) (a b c d : ℝ) :
    (∫ s in (0:ℝ)..2*π,harmonic m a b s*harmonic n c d s)=0 := by
  have diff : (m:ℤ)-n≠0 := by exact sub_ne_zero.mpr (by exact_mod_cast mn)
  have plus : (m:ℤ)+n≠0 := by omega
  have id (s : ℝ) : 2*(harmonic m a b s*harmonic n c d s)=
      harmonic (((m:ℤ)-n:ℤ):ℝ) (a*c+b*d) (b*c-a*d) s+
      harmonic (((m:ℤ)+n:ℤ):ℝ) (a*c-b*d) (b*c+a*d) s := by
    simp only [harmonic,Int.cast_add,Int.cast_sub,Int.cast_natCast,sub_mul,add_mul,cos_sub,cos_add,sin_sub,sin_add]
    ring
  have H:=intervalIntegral.integral_congr (μ:=MeasureTheory.volume) (a:=(0:ℝ)) (b:=2*π) (fun s _=>id s)
  rw [integral_const_mul,integral_add (Continuous.intervalIntegrable (by unfold harmonic;fun_prop) ..)
    (Continuous.intervalIntegrable (by unfold harmonic;fun_prop) ..),harmonic_mean_zero _ diff,harmonic_mean_zero _ plus] at H
  linarith

end AdS5CFT4.Perturbative.PPWave
#print axioms AdS5CFT4.Perturbative.PPWave.different_mode_gram
