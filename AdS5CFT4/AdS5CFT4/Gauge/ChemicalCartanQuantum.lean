import AdS5CFT4.Gauge.ChemicalCartanMeasure
import AdS5CFT4.Gauge.ChemicalCoulombClassical
/-! Grand energy of actual even integer charge Weyl-invariant trial
states in the quantized flat SU(2) relative Cartan plane.
The physical finite-volume inertia is independently fixed by the
original color trace. Standard Schrödinger quadratic-form
quantization of this free selected mode is an input, not a
construction of full interacting SYM. -/
noncomputable section
namespace AdS5CFT4.Gauge.ChemicalCartan
open Real
def inertia(V g:ℝ):ℝ:=2*V/g^2
theorem actual_root_inertia(V g vx vy:ℝ):
    V*ChemicalCoulomb.kinetic g (fun i=>vx*ChemicalCoulomb.rootDiag 0 i)
      (fun i=>vy*ChemicalCoulomb.rootDiag 0 i)=inertia V g*(vx^2+vy^2)/2:=by
  unfold ChemicalCoulomb.kinetic inertia
  simp_rw [ChemicalCoulomb.actual_cross_trace]
  simp [ChemicalCoulomb.rootDiag,Fin.sum_univ_succ]
  ring
def kineticEnergy(I R:ℝ)(n:ℤ):ℝ:=(radialEnergy R n+angularEnergy R n)/(2*I)
def grandEnergy(I μ R:ℝ)(n:ℤ):ℝ:=kineticEnergy I R n-μ*charge R n
def bound(I:ℝ):ℝ:=(radialMoment+angMoment)/(2*I*normMoment)
def trialRadius(n:ℤ):ℝ:=1+|(n:ℝ)|
theorem trial_radius_pos(n:ℤ):0<trialRadius n:=by unfold trialRadius;positivity
theorem actual_energy_bound {I:ℝ}(hI:0<I)(n:ℤ):
    kineticEnergy I (trialRadius n) n≤bound I:=by
  have A:0<normMoment:=actual_norm_pos
  have B:0≤radialMoment:=measured_moments_nonneg.1
  have C:0≤angMoment:=measured_moments_nonneg.2
  let R:=trialRadius n
  have hR:0<R:=trial_radius_pos n
  have R1:1≤R^2:=by
    unfold R trialRadius
    nlinarith [abs_nonneg (n:ℝ)]
  have R2:(n:ℝ)^2≤R^2:=by
    unfold R trialRadius
    nlinarith [abs_nonneg (n:ℝ),sq_abs (n:ℝ)]
  change kineticEnergy I R n≤bound I
  rw [kineticEnergy,actual_measured_radial hR,actual_measured_angular hR]
  unfold bound
  have P:0<2*I*normMoment:=by positivity
  have H:0<R^2*normMoment:=by positivity
  have E:(radialMoment/(R^2*normMoment)+(n:ℝ)^2*angMoment/(R^2*normMoment))/(2*I)=
    ((radialMoment+(n:ℝ)^2*angMoment)/R^2)/(2*I*normMoment):=by
    field_simp [hI.ne',hR.ne',A.ne'] <;> ring
  rw [E]
  apply div_le_div_of_nonneg_right _ P.le
  apply (div_le_iff₀ (sq_pos_of_pos hR)).2
  nlinarith [mul_le_mul_of_nonneg_left R1 B,mul_le_mul_of_nonneg_right R2 C]
theorem actual_Weyl_grand_unbounded {I μ:ℝ}(hI:0<I)(hμ:μ≠0)(D:ℝ):
    ∃k:ℤ, let n:=2*k; let R:=trialRadius n
      0<R ∧ stateNorm R n=1 ∧ charge R n=(n:ℝ) ∧
      (∀r θ,wave R n r (θ+π)=wave R n r θ) ∧ grandEnergy I μ R n<D:=by
  by_cases P:0<μ
  · obtain ⟨k,hk⟩:=exists_nat_gt ((bound I-D)/(2*μ))
    refine ⟨(k:ℤ),?_⟩
    dsimp
    have hR:=trial_radius_pos (2*(k:ℤ))
    refine ⟨hR,actual_norm_normalized hR _,actual_charge_quantized hR _,
      actual_Weyl_trial _ _,?_⟩
    unfold grandEnergy
    rw [actual_charge_quantized hR]
    have H:=actual_energy_bound hI (2*(k:ℤ))
    have M:bound I-D<(k:ℝ)*(2*μ):=(div_lt_iff₀ (by positivity)).mp hk
    push_cast
    linarith
  · have P':0< -μ:=by rcases lt_or_gt_of_ne hμ with h|h;exact neg_pos.mpr h;exact False.elim (P h)
    obtain ⟨k,hk⟩:=exists_nat_gt ((bound I-D)/(2*(-μ)))
    refine ⟨-(k:ℤ),?_⟩
    dsimp
    have hR:=trial_radius_pos (2*(-(k:ℤ)))
    refine ⟨hR,actual_norm_normalized hR _,actual_charge_quantized hR _,
      actual_Weyl_trial _ _,?_⟩
    unfold grandEnergy
    rw [actual_charge_quantized hR]
    have H:=actual_energy_bound hI (2*(-(k:ℤ)))
    have M:bound I-D<(k:ℝ)*(2*(-μ)):=(div_lt_iff₀ (by positivity)).mp hk
    push_cast
    linarith
#print axioms actual_root_inertia
#print axioms actual_energy_bound
#print axioms actual_Weyl_grand_unbounded
end AdS5CFT4.Gauge.ChemicalCartan
