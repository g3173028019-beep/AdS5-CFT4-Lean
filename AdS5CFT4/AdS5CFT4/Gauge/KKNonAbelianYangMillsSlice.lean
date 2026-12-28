import AdS5CFT4.Gauge.KKNonAbelianCartesian
/-! Angular equation equivalence for every unit Y and tangent
pair: Cartesian axis tests recover all 15 source equations.
No complete nonlinear IIB Einstein assertion. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

theorem actual_YM_equation7_iff {L:ℝ}(hL:0<L)(Z:Mat)(hz:skew Z)
    (F:X→X→Mat)(hf:∀μ ν,skew (F μ ν))(μ ν ρ σ:X):
    (∀y a b:Vec,unit y→tangent y a→tangent y b→fullYangMillsSlice L Z F μ ν ρ σ y a b=0) ↔
      equation7 L Z F μ ν ρ σ=0:=by
  rw [←all_angular_pairs_zero_iff]
  constructor
  · intro H y a b hy ha hb
    have J:=H y a b hy ha hb
    rw [actual_full_YM_projection L Z hz F hf μ ν ρ σ y a b hy ha hb] at J
    exact (mul_eq_zero.mp J).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hL.ne'))
  · intro H y a b hy ha hb
    rw [actual_full_YM_projection L Z hz F hf μ ν ρ σ y a b hy ha hb,H y a b hy ha hb,mul_zero]

/-- Unit B=gA to physical Eq.(7): F_A=L F_B and
D(*F_A)=L Z, so the quadratic epsilon wedge carries L².
The condition is exactly L Z=−L² CS4 rather than a separately
fitted coupling. -/
theorem actual_physical_eq7_units {L:ℝ}(hL:0<L)(Z:Mat)(F:X→X→Mat)(μ ν ρ σ:X):
    equation7 L Z F μ ν ρ σ=0 ↔ L•Z= -(L^2)•CS4 F μ ν ρ σ:=by
  exact generic_unit_source_conversion hL.ne' Z (CS4 F μ ν ρ σ)

#print axioms actual_YM_equation7_iff
#print axioms actual_physical_eq7_units
end AdS5CFT4.Gauge.KKNonAbelian
