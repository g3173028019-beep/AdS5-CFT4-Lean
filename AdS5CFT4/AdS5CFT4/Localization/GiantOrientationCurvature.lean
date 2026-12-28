import AdS5CFT4.Localization.GiantOrientationChart
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! Exterior derivative of the actual measured projective-state connection
in the two complex coordinate patch. The real direction derivatives are
computed from the true finite-N measured determinant overlap, giving the
Fubini--Study two-form with weight N. -/
noncomputable section
open Complex
open scoped Classical ComplexConjugate
namespace AdS5CFT4.Localization.GiantOrientation
lemma shift_norm(z u:Chart)(t:ℝ):
    norm2 (shift z u t)=norm2 z+2*t*(H z u).re+t^2*(norm2 u-1):=by
  simp [norm2,shift,H,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  ring
lemma shift_H(z u v:Chart)(t:ℝ):H (shift z u t) v=H z v+(t:ℂ)*H u v:=by
  simp [H,shift,map_add,map_mul]
  ring
lemma norm_jet(z u:Chart):
    HasDerivAt (fun t:ℝ↦norm2 (shift z u t)) (2*(H z u).re) 0:=by
  have H₁:=((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (H z u).re
  have H₂:=((hasDerivAt_id (0:ℝ)).pow 2).mul_const (norm2 u-1)
  convert ((H₁.const_add (norm2 z)).add H₂) using 1
  · funext t;exact shift_norm z u t
  · simp
lemma Him_jet(z u v:Chart):
    HasDerivAt (fun t:ℝ↦(H (shift z u t) v).im) (H u v).im 0:=by
  have J:=((hasDerivAt_id (0:ℝ)).mul_const (H u v).im).const_add (H z v).im
  convert J using 1
  · funext t
    rw [shift_H]
    simp [Complex.add_im,Complex.mul_im]
  · simp
theorem connection_jet(N:ℕ)(z u v:Chart):
    HasDerivAt (fun t:ℝ↦berry N (shift z u t) v)
      ((N:ℝ)*((H u v).im*norm2 z-(H z v).im*(2*(H z u).re))/(norm2 z)^2) 0:=by
  have D:=norm_jet z u
  have V:=Him_jet z u v
  have E:norm2 (shift z u 0)≠0:=(positive _).ne'
  have P:=((V.const_mul (N:ℝ)).div D E)
  convert P using 1
  · rfl
  · simp [shift]
    ring
def curvature(N:ℕ)(z u v:Chart):ℝ:=
  deriv (fun t:ℝ↦berry N (shift z u t) v) 0-
    deriv (fun t:ℝ↦berry N (shift z v t) u) 0
/-- Hermitian Fubini--Study tensor in the affine chart. -/
def kahler(z u v:Chart):ℂ:=
  H u v/(norm2 z:ℂ)-conj (H z u)*H z v/(norm2 z:ℂ)^2
lemma H_reverse(u v:Chart):H v u=conj (H u v):=by
  simp [H,map_add,map_mul]
  ring
theorem measured_curvature(N:ℕ)(z u v:Chart):
    curvature N z u v=2*(N:ℝ)*(kahler z u v).im:=by
  rw [curvature,(connection_jet N z u v).deriv,(connection_jet N z v u).deriv,H_reverse u v]
  simp [kahler,Complex.sub_im,Complex.div_im,Complex.normSq_ofReal,Complex.mul_im,Complex.mul_re,pow_two]
  field_simp [(positive z).ne']
  <;> ring
#print axioms measured_curvature
end AdS5CFT4.Localization.GiantOrientation
