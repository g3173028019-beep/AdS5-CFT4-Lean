import AdS5CFT4.Localization.KonishiLineBOE
/-! A genuine consistency test: differentiating the quadratic
leading Wilson scalar source ζ is the integrated one fixed line
insertion, with the complementary ordered domains sewn exactly.
No claim about source renormalization or higher-loop path integrals. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.KonishiLine

def leadingSource(N:ℕ)(κ:ℝ)(w:Fin 6→ℝ)(r z ζ:ℝ):ℝ:=ζ^2*rawOne N κ w r z
theorem source_D(N:ℕ)(κ:ℝ)(w:Fin 6→ℝ)(r z ζ:ℝ):
    HasDerivAt (leadingSource N κ w r z) (2*ζ*rawOne N κ w r z) ζ:=by
  convert (hasDerivAt_pow 2 ζ).mul_const (rawOne N κ w r z) using 1
  · rfl
  · norm_num

theorem mixed_i{N:ℕ}(H:1<N)(κ:ℝ)(w:Fin 6→ℝ){r:ℝ}(R:0<r)(z:ℝ):
    Integrable (rawMixed N κ w r z):=by
  have E:(rawMixed N κ w r z)=(fun t↦(κ^2*w 5*DefectWeak.cas N (1/N)*π/r)*leg r z t):=funext (raw_mixed_exact H κ w R z)
  rw [E]
  exact (leg_i R z).const_mul _
theorem source_integrated{N:ℕ}(H:1<N)(κ:ℝ)(w:Fin 6→ℝ){r:ℝ}(R:0<r)(z:ℝ):
    (∫t:ℝ,rawMixed N κ w r z t)=2*rawOne N κ w r z:=by
  simp_rw [raw_mixed_exact H κ w R z]
  rw [integral_const_mul,full_line R z,raw_one_exact H κ w R z]
  ring
theorem source_consistent{N:ℕ}(H:1<N)(κ:ℝ)(w:Fin 6→ℝ){r:ℝ}(R:0<r)(z:ℝ):
    deriv (leadingSource N κ w r z) 1=(∫t:ℝ,rawMixed N κ w r z t):=by
  rw [(source_D N κ w r z 1).deriv,source_integrated H κ w R z]
  ring

#print axioms source_integrated
#print axioms source_consistent
end AdS5CFT4.Localization.KonishiLine
