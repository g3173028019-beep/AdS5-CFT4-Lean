import AdS5CFT4.Localization.InstantonChiSphere
import AdS5CFT4.Localization.InstantonShell
/-! # Joint angular and radial convergence for true gauge-side insertions
The full Cartesian weighted χ integral is tested with an arbitrary angular
observable and an actual event in the radial variable. It gives the
four-dimensional field theory's conditional S⁵ distribution, not a
statement that an observer in flat 4d gains five new spatial directions. -/
open MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.InstantonJointShell
open AdS5CFT4.Moduli InstantonChiSphere InstantonChiRadial InstantonShell
def normalized (n:ℕ) (ρ:ℝ) (G:FiveSphere→ℝ) (F:ℝ→ℝ):=
  cartesian n ρ G F/cartesian n ρ (fun _ ↦1) (fun _ ↦1)
def angle (G:FiveSphere→ℝ):=(∫s:FiveSphere,G s ∂sphereMeasure)/π^3
theorem independent (n:ℕ) (ρ:ℝ) (G:FiveSphere→ℝ) (F:ℝ→ℝ):
    normalized n ρ G F=angle G*expect n ρ F := by
  simp only [normalized,polar,integral_const,smul_eq_mul,mul_one,one_mul,fiveSphere_area,angle,expect,
    moment,Nat.mul_zero,pow_zero];ring
theorem physical_off_shell {ρ ε:ℝ} (h:0<ρ) (e:0<ε) (n:ℕ) (G:FiveSphere→ℝ):
    |normalized n ρ G (event n ρ ε)|≤|angle G|/(2*N n*ε^2) := by
  rw [independent,abs_mul,abs_of_nonneg (tail h e n).1,div_eq_mul_inv]
  simpa only [one_div] using mul_le_mul_of_nonneg_left (tail h e n).2 (abs_nonneg (angle G))
theorem angle_on_shell {ρ ε:ℝ} (h:0<ρ) (e:0<ε) (G:FiveSphere→ℝ):
    Tendsto (fun n:ℕ ↦normalized n ρ G (fun r↦1-event n ρ ε r)) atTop (𝓝 (angle G)) := by
  have I (n:ℕ) : IntegrableOn (fun r ↦event n ρ ε r*w n ρ r) (Ioi 0):=by
    have E:=l1 h n 0;simp only [Nat.mul_zero,pow_zero,one_mul] at E
    have ev:Measurable (event n ρ ε):=by
      unfold event;apply Measurable.ite (measurableSet_le measurable_const (by unfold scaled;fun_prop)) measurable_const measurable_const
    apply E.mono' ((ev.mul (show Measurable (w n ρ) by unfold w;fun_prop)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have W:0≤w n ρ r:=by unfold w;exact mul_nonneg (pow_nonneg hr.out.le _) (exp_pos _).le
    simp only [Pi.mul_apply];unfold event;split_ifs <;>simp [Real.norm_eq_abs,abs_of_nonneg W,W]
  have A (n:ℕ) : expect n ρ (fun r ↦1-event n ρ ε r)=1-expect n ρ (event n ρ ε) := by
    have E:=l1 h n 0;simp only [Nat.mul_zero,pow_zero,one_mul] at E
    simp only [expect,sub_mul,one_mul];rw [integral_sub E (I n),sub_div]
    have T:=pos h n 0;simp only [moment,Nat.mul_zero,pow_zero,one_mul] at T ⊢;rw [div_self T.ne']
  have H : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simp_rw [independent,A];simpa using (H.sub (weak_shell h e)).const_mul (angle G)
#print axioms independent
#print axioms angle_on_shell
end AdS5CFT4.Localization.InstantonJointShell


