import AdS5CFT4.Moduli.D3MagneticOpenMass
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exact finite α′ comparison with the one-W instability threshold:
the magnetic angle difference never exceeds the corresponding
field-strength difference. Therefore finite string scale does not
produce a selected negative branch when the physical W gap is
nonnegative. The strict W-instability regime is recovered at small α′. -/
noncomputable section
namespace AdS5CFT4.Moduli.OpenMagnetic
open Real Filter Set
open scoped Topology

theorem actual_regulated_mass(α M b0 b1:ℝ):
    Tendsto (fun q=>M^2+(NSReg (twist b0 b1) q+lowestNSOsc b0 b1)/α) (𝓝[<]1)
      (𝓝 (NSmass α M b0 b1)):=by
  exact (((true_NS_zero_point (twist b0 b1)).add_const (lowestNSOsc b0 b1)).div_const α).const_add (M^2)

theorem angle_defect_mono:Monotone (fun x:ℝ=>x-arctan x):=by
  apply monotone_of_deriv_nonneg
  · intro x
    exact ((hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)).differentiableAt
  · intro x
    have D:HasDerivAt (fun x=>x-arctan x) (1-1/(1+x^2)) x:=
      (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
    rw [D.deriv]
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg x])

theorem actual_arctan_difference_bound(x y:ℝ):|arctan x-arctan y|≤|x-y|:=by
  rcases le_total x y with h|h
  · have E:=angle_defect_mono h
    have A:=arctan_mono h
    rw [abs_of_nonpos (sub_nonpos.mpr A),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · have E:=angle_defect_mono h
    have A:=arctan_mono h
    rw [abs_of_nonneg (sub_nonneg.mpr A),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

theorem true_finite_shift_bound {α:ℝ}(ap:0<α)(B0 B1:ℝ):
    |physicalAngle α B0 B1|/(2*π*α)≤|B0-B1|:=by
  unfold physicalAngle relativeAngle magneticAngle
  apply (div_le_iff₀ (by positivity:0<2*π*α)).mpr
  have A:=actual_arctan_difference_bound (stringScale α*B0) (stringScale α*B1)
  rw [←mul_sub,abs_mul,abs_of_pos (stringScale_pos ap)] at A
  unfold stringScale at A ⊢
  nlinarith [A]

theorem finite_alpha_no_W_stable_tachyon {α:ℝ}(ap:0<α)(M B0 B1:ℝ)(H:|B0-B1|≤M^2):
    0≤NSmass α M (stringScale α*B0) (stringScale α*B1):=by
  rw [mass_formula]
  have A:=true_finite_shift_bound ap B0 B1
  unfold physicalAngle at A
  exact sub_nonneg.mpr (A.trans H)

#print axioms actual_regulated_mass
#print axioms true_finite_shift_bound
#print axioms finite_alpha_no_W_stable_tachyon
end AdS5CFT4.Moduli.OpenMagnetic
