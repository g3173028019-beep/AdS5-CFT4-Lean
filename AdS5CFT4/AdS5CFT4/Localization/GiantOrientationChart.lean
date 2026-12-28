import AdS5CFT4.Localization.GiantOrientationGram
import Mathlib.Analysis.Calculus.Deriv.Basic
/-! Actual projective chart of the determinant coherent rays. The
linear derivative of the measured Gram divided by its base self-norm
defines the Berry one-form (its imaginary part). This definition is
gauge-dependent, as expected; the subsequent two-form is intrinsic. -/
noncomputable section
open Complex
open scoped Classical ComplexConjugate
namespace AdS5CFT4.Localization.GiantOrientation
open AdS5CFT4.Protected WickReal.Frame
abbrev Chart : Type := ℂ × ℂ
def chart(z:Chart):Mode:=![1,z.1,z.2]
def tangent(v:Chart):Mode:=![0,v.1,v.2]
def shift(z v:Chart)(t:ℝ):Chart:=(z.1+t*v.1,z.2+t*v.2)
def norm2(z:Chart):ℝ:=1+normSq z.1+normSq z.2
def H(z v:Chart):ℂ:=conj z.1*v.1+conj z.2*v.2
lemma positive(z:Chart):0<norm2 z:=by unfold norm2;linarith [Complex.normSq_nonneg z.1,Complex.normSq_nonneg z.2]
lemma chart_self(z:Chart):pairing (chart z) (chart z)=(norm2 z:ℂ):=by
  simp [pairing,chart,Fin.sum_univ_three,norm2,Complex.mul_conj,mul_comm (conj z.1) z.1,mul_comm (conj z.2) z.2]
lemma chart_shift(z v:Chart)(t:ℝ):
    pairing (chart z) (chart (shift z v t))=(norm2 z:ℂ)+(t:ℂ)*H z v:=by
  have E:=chart_self z
  simp [pairing,chart,Fin.sum_univ_three] at E ⊢
  unfold shift H
  simp only
  rw [←E]
  ring
def overlap(N:ℕ)(z v:Chart)(t:ℝ):ℂ:=
  Gaussian.inner (coherent N (chart z)) (coherent N (chart (shift z v t))) /
    Gaussian.inner (coherent N (chart z)) (coherent N (chart z))
lemma overlap_value(N:ℕ)(z v:Chart)(t:ℝ):
    overlap N z v t=(((norm2 z:ℂ)+(t:ℂ)*H z v)/(norm2 z:ℂ))^N:=by
  have E:(norm2 z:ℂ)≠0:=by exact_mod_cast (positive z).ne'
  have F:(N.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero N
  rw [overlap,true_Gram,true_Gram,chart_shift,chart_self,div_pow]
  field_simp
lemma overlap_jet(N:ℕ)(z v:Chart):
    HasDerivAt (overlap N z v) ((N:ℂ)*H z v/(norm2 z:ℂ)) 0:=by
  have E:(norm2 z:ℂ)≠0:=by exact_mod_cast (positive z).ne'
  have J:HasDerivAt (fun t:ℝ↦((norm2 z:ℂ)+(t:ℂ)*H z v)/(norm2 z:ℂ)) (H z v/(norm2 z:ℂ)) 0:=by
    simpa using (((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=0)).mul_const (H z v)).const_add (norm2 z:ℂ)).div_const (norm2 z:ℂ)
  convert J.pow N using 1
  · funext t; exact overlap_value N z v t
  · simp [E];ring
/-- Direct measured overlap derivative, not a stipulated Kähler potential. -/
def berry(N:ℕ)(z v:Chart):ℝ:=(N:ℝ)*(H z v).im/norm2 z
theorem measured_connection(N:ℕ)(z v:Chart):
    (deriv (overlap N z v) 0).im=berry N z v:=by
  rw [(overlap_jet N z v).deriv]
  simp [berry,Complex.div_im,Complex.normSq_ofReal]
  field_simp [(positive z).ne']
#print axioms overlap_jet
#print axioms measured_connection
end AdS5CFT4.Localization.GiantOrientation
