import AdS5CFT4.Localization.SurfaceBendingPhysical
/-! Exact decoupling of the Cartesian translation (zero Fourier mode)
from every nonzero integral angular mode of the selected quadratic
two-scalar DBI-WZ action. No background-angle averaging ansatz. -/
noncomputable section
open Real Matrix intervalIntegral MeasureTheory
namespace AdS5CFT4.Localization.SurfaceBending
theorem pol_quad(κ z t:ℝ)(P Q:Matrix (Fin 2) (Fin 4) ℝ):
    normalizedHess κ z (P+t•Q)=normalizedHess κ z P+t*(normalizedHess κ z (P+Q)-
      normalizedHess κ z P-normalizedHess κ z Q)+t^2*normalizedHess κ z Q:=by
  unfold normalizedHess dotcol wedge c
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring
theorem polar_pair(κ z x y:ℝ)(P Q R:Matrix (Fin 2) (Fin 4) ℝ):
    normalizedHess κ z (P+x•Q+y•R)-normalizedHess κ z P-
      normalizedHess κ z (x•Q+y•R)=
      x*(normalizedHess κ z (P+Q)-normalizedHess κ z P-normalizedHess κ z Q)+
      y*(normalizedHess κ z (P+R)-normalizedHess κ z P-normalizedHess κ z R):=by
  unfold normalizedHess dotcol wedge c
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring
theorem cosine_integral {n:ℕ}(N:0<n):
    (∫φ in (0:ℝ)..2*π,cos ((n:ℝ)*φ))=0:=by
  have A:∀x:ℝ,HasDerivAt (fun t↦sin ((n:ℝ)*t)/(n:ℝ)) (cos ((n:ℝ)*x)) x:=by
    intro x
    convert ((((hasDerivAt_id x).const_mul (n:ℝ)).sin).div_const (n:ℝ)) using 1
    simp only [id_eq,mul_one];field_simp [show (n:ℝ)≠0 by exact_mod_cast N.ne'] <;>rfl
  rw [integral_eq_sub_of_hasDerivAt (fun x _↦A x) ((by fun_prop : Continuous (fun x:ℝ↦cos ((n:ℝ)*x))).intervalIntegrable _ _)]
  have E:sin ((n:ℝ)*(2*π))=0:=by rw [show (n:ℝ)*(2*π)=↑(2*n:ℕ)*π by push_cast;ring,sin_nat_mul_pi]
  simp [E]
theorem sine_integral {n:ℕ}(N:0<n):
    (∫φ in (0:ℝ)..2*π,sin ((n:ℝ)*φ))=0:=by
  have A:∀x:ℝ,HasDerivAt (fun t↦-cos ((n:ℝ)*t)/(n:ℝ)) (sin ((n:ℝ)*x)) x:=by
    intro x
    convert ((((hasDerivAt_id x).const_mul (n:ℝ)).cos).div_const (n:ℝ)).neg using 1
    all_goals first | rfl | (simp only [id_eq,mul_one];field_simp [show (n:ℝ)≠0 by exact_mod_cast N.ne'] <;>rfl)
  rw [integral_eq_sub_of_hasDerivAt (fun x _↦A x) ((by fun_prop : Continuous (fun x:ℝ↦sin ((n:ℝ)*x))).intervalIntegrable _ _)]
  simp [cos_nat_mul_two_pi]
theorem zero_orthogonal (κ z:ℝ)(P Q R:Matrix (Fin 2) (Fin 4) ℝ){n:ℕ}(N:0<n):
    (∫φ in (0:ℝ)..2*π,
      normalizedHess κ z (P+cos ((n:ℝ)*φ)•Q+sin ((n:ℝ)*φ)•R)-
      normalizedHess κ z P-
      normalizedHess κ z (cos ((n:ℝ)*φ)•Q+sin ((n:ℝ)*φ)•R))=0:=by
  simp_rw [polar_pair]
  let a:=normalizedHess κ z (P+Q)-normalizedHess κ z P-normalizedHess κ z Q
  let b:=normalizedHess κ z (P+R)-normalizedHess κ z P-normalizedHess κ z R
  have A:Continuous (fun φ:ℝ↦cos ((n:ℝ)*φ)*a):=by fun_prop
  have B:Continuous (fun φ:ℝ↦sin ((n:ℝ)*φ)*b):=by fun_prop
  change (∫φ in (0:ℝ)..2*π,cos ((n:ℝ)*φ)*a+sin ((n:ℝ)*φ)*b)=0
  rw [intervalIntegral.integral_add (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,cosine_integral N,sine_integral N]
  ring
#print axioms zero_orthogonal
end AdS5CFT4.Localization.SurfaceBending
