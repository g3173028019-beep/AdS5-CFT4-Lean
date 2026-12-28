import AdS5CFT4.Perturbative.KonishiInstantonSplit
/-! # Exact small-size coefficient of the physical four-dimensional center integral

The two physical UV regions each contribute the measured radial mass
π²/20. Domination is uniform in size on all of R⁴ after the exact split,
including the coinciding-center regions. No dimensional continuation is
used.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiInstanton
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten (E4)
open AdS5CFT4.Protected.Witten.MaxwellSource (scalar scalarL1 radial_mass)
open scoped Topology

def massProfile (y : E4) (r : ℝ) : ℝ := 2*(∫ u:E4,scaled r y u)

theorem scaled_continuous {y : E4} (hy : y≠0) (u : E4) :
    Continuous (fun r:ℝ=>scaled r y u) := by
  have C : Continuous (fun r:ℝ=>den r y (r•u)) := by unfold den D;fun_prop
  exact continuous_const.div C (fun r=>(den_pos r hy _).ne')

theorem mass_continuous {y : E4} (hy : y≠0) : Continuous (massProfile y) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  unfold massProfile
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u:E4=>scalar 6 u*((‖y‖/2)^12)⁻¹)
    (Eventually.of_forall (fun s=>(scaled_integrable s hy).aestronglyMeasurable))
    (Eventually.of_forall (fun s=>ae_of_all _ (scaled_bound s hy)))
    ((scalarL1 6 (by norm_num)).mul_const _) ?_
  exact ae_of_all _ (fun u=>(scaled_continuous hy u).continuousAt)

theorem mass_bound {y : E4} (hy : y≠0) (r : ℝ) :
    ‖massProfile y r‖≤2*(π^2/20)*((‖y‖/2)^12)⁻¹ := by
  unfold massProfile
  rw [norm_mul,Real.norm_eq_abs (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc _≤ ∫ u:E4,scalar 6 u*((‖y‖/2)^12)⁻¹ := by
        apply norm_integral_le_of_norm_le ((scalarL1 6 (by norm_num)).mul_const _)
        exact ae_of_all _ (scaled_bound r hy)
       _=_ := by rw [integral_mul_const,radial_mass 6 (by norm_num)];norm_num

theorem scaled_zero (y u : E4) :
    scaled 0 y u=scalar 6 u/(‖y‖^12) := by
  unfold scaled den D
  simp [norm_neg]
  ring

theorem mass_zero (y : E4) : massProfile y 0=π^2/(10*‖y‖^12) := by
  unfold massProfile
  simp_rw [scaled_zero,div_eq_mul_inv,integral_mul_const,radial_mass 6 (by norm_num)]
  push_cast
  ring

theorem actual_UV_residue {y : E4} (hy : y≠0) :
    Tendsto (fun r:ℝ=>∫ x:E4,full r y x) (𝓝[>] (0:ℝ)) (𝓝 (π^2/(10*‖y‖^12))) := by
  rw [←mass_zero y]
  apply Tendsto.congr' _ ((mass_continuous hy).continuousAt.continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (full_mass hr hy).symm

#print axioms mass_continuous
#print axioms mass_zero
#print axioms actual_UV_residue
end AdS5CFT4.Perturbative.KonishiInstanton
