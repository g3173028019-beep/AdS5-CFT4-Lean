import AdS5CFT4.Localization.WilsonComplexPlanar
import AdS5CFT4.Localization.WilsonPlanarRadiusLimit
/-! The true finite polynomial has only simple negative-real roots.
Factoring that polynomial and using the reverse triangle inequality
in every factor bounds its complex modulus below by its value
at the corresponding negative real radius. The planar limit then
excludes every complex zero closer than the verified first real one. -/
noncomputable section
open Complex Filter Finset Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros

lemma root_re_bound(n:ℕ)(N:0 < n){r:ℂ}(R:r∈rootSet n){a:ℝ}(A:a<radiusU n):
    a/((n:ℝ)+1) < -r.re:=by
  have H:radiusU n ≤ sPole n r/4:=by
    unfold radiusU
    exact div_le_div_of_nonneg_right ((minRoot_spec n N).2 r R) (by norm_num)
  have T:=A.trans_le H
  unfold sPole scale at T
  have E: -r.re/(1/(4*((n:ℝ)+1)))/4= -r.re*((n:ℝ)+1):=by
    field_simp <;> ring
  rw [E] at T
  exact (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).2 T

lemma factor_bound(n:ℕ)(N:0 < n)(z:ℂ)(Z:‖z‖<radiusU n){r:ℂ}(R:r∈rootSet n):
    ‖((-‖z‖/((n:ℝ)+1):ℝ):ℂ)-r‖ ≤ ‖z/((n:ℂ)+1)-r‖:=by
  have H:=root_re_bound n N R Z
  have S:r=(r.re:ℂ):=by
    apply Complex.ext <;> simp [(roots_exact n).2.2 r R]
  have Q:‖r‖= -r.re:=by
    conv_lhs=>rw [S,Complex.norm_real,Real.norm_eq_abs,abs_of_neg ((roots_exact n).2.2 r R).2]
  have K:‖z/((n:ℂ)+1)‖=‖z‖/((n:ℝ)+1):=by
    rw [norm_div,←Complex.ofReal_one,←Complex.ofReal_natCast,←Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have E:‖((-‖z‖/((n:ℝ)+1):ℝ):ℂ)-r‖= -r.re-‖z‖/((n:ℝ)+1):=by
    have T:0 < -‖z‖/((n:ℝ)+1)-r.re:=by
      rw [neg_div]
      apply sub_pos.mpr
      simpa using neg_lt_neg H
    conv_lhs=>rw [S,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos T]
    rw [neg_div]
    ring
  rw [E,←Q,←K, norm_sub_rev]
  exact norm_sub_norm_le r _

#print axioms factor_bound
end AdS5CFT4.Localization.WilsonZeros
