import AdS5CFT4.Localization.LargeChargeBarnesSum
import AdS5CFT4.Localization.MassAction
/-! The vacuum subtraction in the mixed mass Hessian is not omitted.
The same shrinking bare coupling acting on the j=0 Gaussian state
has insertion bounded by a constant/j, using the exact vacuum
radial first moment and the globally valid Barnes quadratic bound.
-/
noncomputable section
open Real MeasureTheory Filter Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeRadial
open MassKernel JanusGaugeFrame TTStarRadialMeasure TTStarLaguerreTower TTStarHankel MassLocal
def vacuumBarnes{N:ℕ}(c:ℝ)(j:ℕ):ℝ:=
  ∫u:SU N,stateDensity 0 u*kernel (radialArg c j u)
lemma vacuum_density{N:ℕ}(u:SU N):
    stateDensity 0 u=exp (-‖u‖^2)/raw N 0 1:=by simp [stateDensity,normalizer,TTStarLaguerreTower.P,h,rising_zero]
lemma vacuum_first_int{N:ℕ}(N2:1<N):Integrable (fun u:SU N↦stateDensity 0 u*‖u‖^2):=by
  simp_rw [vacuum_density,show ∀u:SU N,exp (-‖u‖^2)/raw N 0 1*‖u‖^2=
    (‖u‖^2*exp (-‖u‖^2))/raw N 0 1 by intro;ring]
  have H:=raw_integrable N2 1 (by norm_num:0<(1:ℝ))
  simpa using H.div_const (raw N 0 1)
lemma vacuum_first{N:ℕ}(N2:1<N):
    (∫u:SU N,stateDensity 0 u*‖u‖^2)=shape N:=by
  simp_rw [vacuum_density,show ∀u:SU N,exp (-‖u‖^2)/raw N 0 1*‖u‖^2=
    (‖u‖^2*exp (-‖u‖^2))/raw N 0 1 by intro;ring]
  rw [integral_div]
  have E:(∫u:SU N,‖u‖^2*exp (-‖u‖^2))=TTStarRadialMeasure.raw N 1 1:=by
    unfold TTStarRadialMeasure.raw;norm_num
  rw [E,normalized_radial N2 1 (by norm_num:0<(1:ℝ))]
  simp [rising_succ,rising_zero]
lemma vacuum_int{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ):
    Integrable (fun u:SU N↦stateDensity 0 u*kernel (radialArg c j u)):=by
  apply ((vacuum_first_int N2).const_mul (6*c^2*((j:ℝ)⁻¹)*moment 3)).mono'
  · have A:Measurable (radialArg (N:=N) c j):=by unfold radialArg;fun_prop
    have B:Measurable (stateDensity (N:=N) 0):=by unfold stateDensity;fun_prop
    exact (B.mul (MassAction.measurable_kernel.comp A)).aestronglyMeasurable
  · exact Eventually.of_forall (fun u↦by
      rw [Real.norm_of_nonneg (mul_nonneg (density_nonneg N2 0 u) (bounds _).1)]
      have H:=mul_le_mul_of_nonneg_left (bounds (radialArg c j u)).2.1 (density_nonneg N2 0 u)
      rw [radialArg_sq] at H
      convert H using 1 <;> ring)
lemma vacuum_bound{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ):
    0 ≤ vacuumBarnes (N:=N) c j ∧ vacuumBarnes (N:=N) c j ≤ 
      (6*c^2*moment 3*shape N)*((j:ℝ)⁻¹):=by
  refine ⟨integral_nonneg (fun u↦mul_nonneg (density_nonneg N2 0 u) (bounds _).1),?_⟩
  unfold vacuumBarnes
  calc _ ≤ ∫u:SU N,(6*c^2*((j:ℝ)⁻¹)*moment 3)*(stateDensity 0 u*‖u‖^2):=
    integral_mono (vacuum_int N2 c j) ((vacuum_first_int N2).const_mul _) (fun u↦by
      have H:=mul_le_mul_of_nonneg_left (bounds (radialArg c j u)).2.1 (density_nonneg N2 0 u)
      rw [radialArg_sq] at H
      convert H using 1 <;> ring)
    _=_:=by rw [integral_const_mul,vacuum_first N2];ring
theorem vacuum_vanish{N:ℕ}(N2:1<N)(c:ℝ):
    Tendsto (vacuumBarnes (N:=N) c) atTop (𝓝 0):=by
  apply squeeze_zero (fun j↦(vacuum_bound N2 c j).1) (fun j↦(vacuum_bound N2 c j).2)
  have H:Tendsto (fun j:ℕ↦(j:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using H.const_mul (6*c^2*moment 3*shape N)
theorem connected_barnes_limit{N:ℕ}(N2:1<N)(c:ℝ):
    Tendsto (fun j:ℕ↦barnesAverage (N:=N) c j-vacuumBarnes (N:=N) c j) atTop
      (𝓝 (∑'m,limitingRow m c)):=by
  simpa using (actual_barnes_limit N2 c).sub (vacuum_vanish N2 c)
#print axioms connected_barnes_limit
end AdS5CFT4.Localization.LargeChargeRadial
