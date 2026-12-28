import AdS5CFT4.Localization.HalfShiftBarnesMode
import Mathlib.Analysis.Normed.Group.FunctionSeries
/-! Local uniform convergence and a global linear mass-curvature envelope,
rather than a finite-order expansion at an unbounded Cartan eigenvalue. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.HalfShiftBarnes
open MassKernel

theorem mode_continuous (j:ℕ) {d:ℝ}(hd:|d|≤1/2):Continuous (mode j d) := by
  have P:=shifted_pos j hd
  have A:Continuous (fun y:ℝ ↦ p j*((p j+d)^2-y^2)) := by fun_prop
  have B:Continuous (fun y:ℝ ↦ ((p j+d)^2+y^2)^2) := by fun_prop
  have D:∀y:ℝ,((p j+d)^2+y^2)^2≠0 := by intro y;positivity
  exact continuous_const.sub (A.div₀ B D)

theorem kernel_continuousOn {d:ℝ}(hd:|d|≤1/2)(R:ℝ)(hr:0≤R):
    ContinuousOn (kernel d) (Icc (-R) R) := by
  unfold kernel
  apply continuousOn_tsum (fun j ↦(mode_continuous j hd).continuousOn)
    ((sum_moment (by decide:1<2)).mul_left (5+48*R^2))
  intro j y hy
  rw [Real.norm_eq_abs]
  have B:y^2≤R^2:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) 2
  have P:=p_pos j
  exact (mode_bound j hd y).trans ((show (5+48*y^2)/(p j)^2≤(5+48*R^2)/(p j)^2 by gcongr).trans_eq (by ring))

theorem kernel_continuous {d:ℝ}(hd:|d|≤1/2):Continuous (kernel d):=by
  rw [continuous_iff_continuousAt]
  intro y
  let R:=|y|+1
  have hr:0≤R:=by unfold R;positivity
  have B:y∈Ioo (-R) R:=by unfold R;constructor <;> linarith [neg_abs_le y,le_abs_self y]
  exact ((kernel_continuousOn hd R hr) y ⟨B.1.le,B.2.le⟩).continuousAt (Icc_mem_nhds B.1 B.2)

theorem mode_linear (j:ℕ){d:ℝ}(hd:|d|≤1/2)(y:ℝ):
    |mode j d y|≤(5+12*|y|)/(p j)^2 := by
  have H:=p_pos j
  have P:=p_one j
  let a:=p j+d
  have A:0<a:=shifted_pos j hd
  have t:p j/2≤a:=by unfold a;linarith [(abs_le.mp hd).1]
  have t2:(p j)^2/4≤a^2:=by nlinarith [sq_nonneg (a-p j/2)]
  have t3:(p j)^3/8≤a^3:=by
    nlinarith only [mul_nonneg (sub_nonneg.mpr t) (sq_nonneg a),
      mul_nonneg (sub_nonneg.mpr t2) (show 0≤p j/2 by positivity)]
  have B:|d*(2*p j+d)/(p j*a^2)|≤5/(p j)^2:=by
    rw [abs_div,abs_mul,abs_of_pos (show 0<p j*a^2 by positivity),
      abs_of_pos (show 0<2*p j+d by linarith [(abs_le.mp hd).1])]
    have q:|d| * (2*p j+d)≤5*p j/4:=by
      calc
        _≤(1/2)*(2*p j+d):=mul_le_mul_of_nonneg_right hd (by linarith [(abs_le.mp hd).1])
        _≤_:=by linarith [(abs_le.mp hd).2]
    calc
      _≤(5*p j/4)/(p j*a^2):=div_le_div_of_nonneg_right q (by positivity)
      _=5/(4*a^2):=by field_simp <;> ring
      _≤_:=div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [t2])
  have D:0<a^2+y^2:=by positivity
  have C:p j*y^2*(3*a^2+y^2)/(a^2*(a^2+y^2)^2)≤3*p j*y^2/(a^2*(a^2+y^2)):=by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [show 0≤p j*a^4*y^4 by positivity,show 0≤p j*a^2*y^6 by positivity]
  have K:2*a*|y|≤a^2+y^2:=by nlinarith [sq_nonneg (a-|y|),sq_abs y]
  have J:3*p j*y^2/(a^2*(a^2+y^2))≤3*p j*|y|/(2*a^3):=by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (show 0≤3*p j*a^2*|y| by positivity) (sub_nonneg.mpr K),sq_abs y,
      congrArg (fun x:ℝ ↦3*p j*a^3*x) (sq_abs y)]
  have F:3*p j*|y|/(2*a^3)≤12*|y|/(p j)^2:=by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (abs_nonneg y) (sub_nonneg.mpr t3)]
  rw [split j hd]
  change |d*(2*p j+d)/(p j*a^2)+p j*y^2*(3*a^2+y^2)/(a^2*(a^2+y^2)^2)|≤_
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (by positivity : 0≤p j*y^2*(3*a^2+y^2)/(a^2*(a^2+y^2)^2))]
  exact (add_le_add B (C.trans (J.trans F))).trans_eq (by ring)

theorem kernel_linear {d:ℝ}(hd:|d|≤1/2)(y:ℝ):
    |kernel d y|≤(5+12*|y|)*moment 2 := by
  unfold kernel moment
  have S:Summable (fun j ↦‖mode j d y‖) := (summable_mode hd y).norm
  rw [←tsum_mul_left,←Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm S).trans
  exact S.tsum_le_tsum (fun j ↦by rw [Real.norm_eq_abs];exact (mode_linear j hd y).trans_eq (by ring))
    ((sum_moment (by decide:1<2)).mul_left _)

theorem kernel_unshifted_zero : kernel 0 0=0 := by
  unfold kernel
  have E:∀j,mode j 0 0=0:=by
    intro j;have P:=p_pos j
    unfold mode
    field_simp
    <;> ring
  simp [E]
#print axioms kernel_continuous
#print axioms kernel_linear
end AdS5CFT4.Localization.HalfShiftBarnes
