import AdS5CFT4.Perturbative.QSCKonishiSeedDefectBound
import Mathlib.Analysis.PSeries

/-! Absolute summability of the actual finite-spin
mixed-Q transfer defect, uniformly on the entire high
upper domain. The sharper bound also tends to zero as
the initial physical rapidity goes to infinity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Real Filter
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

def towerMajor(n:ℕ):ℝ:=1/(1+(n:ℝ))^2

theorem towerMajor_nonneg(n:ℕ):0≤towerMajor n:=by unfold towerMajor;positivity

theorem towerMajor_sum : Summable towerMajor:=by
  have H:Summable (fun n:ℕ=>1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by norm_num)
  have J:=H.comp_injective (add_left_injective 1)
  apply J.congr
  intro n
  simp [towerMajor,add_comm]

def KinMatrixSeed.defects {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(z:ℂ)(n:ℕ):Mat4:=
  defectOrbit (physicalPChart p) (physicalRChart r) S.full z n

theorem actual_orbit_defect_refined {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z)(n:ℕ):
    ‖S.defects z n‖≤(B.cap^2/‖z‖^15)*towerMajor n:=by
  have H:=actual_seed_defect_bound S B D E N (rising z n) (high_rising _ _ Z n)
  obtain ⟨A,C⟩:=high_rising_bound _ z Z n
  have Z0:0<‖z‖:=by linarith [high_norm _ _ Z]
  calc
    ‖S.defects z n‖≤B.cap^2/‖rising z n‖^17:=H
    _≤B.cap^2/(‖z‖^15*(1+(n:ℝ))^2):=by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [show (17:ℕ)=15+2 by decide,pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) A _) (pow_le_pow_left₀ (by positivity) C _)
        (by positivity) (by positivity)
    _=_:=by unfold towerMajor;field_simp [Z0.ne'] <;>ring

theorem actual_orbit_defect_uniform {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z)(n:ℕ):
    ‖S.defects z n‖≤B.cap^2*towerMajor n:=
  (actual_orbit_defect_refined S B D E N z Z n).trans
    (mul_le_mul_of_nonneg_right
      (div_le_self (sq_nonneg _) (one_le_pow₀ (high_norm _ _ Z))) (towerMajor_nonneg n))

theorem actual_orbit_defect_summable {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    Summable (fun n=>‖S.defects z n‖):=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (actual_orbit_defect_uniform S B D E N z Z)
    (towerMajor_sum.mul_left _)

theorem vertical_inverse_tendsto(z:ℂ)(ρ:ℝ)(Z:High ρ z):
    Tendsto (fun n:ℕ=>(rising z n)⁻¹) atTop (𝓝 0):=by
  have A:Tendsto (fun n:ℕ=>‖rising z n‖) atTop atTop:=
    tendsto_atTop_mono (fun n=>(high_rising_bound ρ z Z n).2)
      (tendsto_atTop_add_const_left atTop 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have B: Tendsto (fun n:ℕ=>‖(rising z n)⁻¹‖) atTop (𝓝 0):=by
    simpa only [Function.comp_def,norm_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp A
  exact tendsto_zero_iff_norm_tendsto_zero.mpr B

#print axioms actual_orbit_defect_summable
#print axioms actual_orbit_defect_refined
#print axioms vertical_inverse_tendsto
end AdS5CFT4.Perturbative.QSC.MixedQ
