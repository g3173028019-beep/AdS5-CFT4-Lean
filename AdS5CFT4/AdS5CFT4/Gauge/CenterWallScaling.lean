import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! The selected classical strong probe need not obey the weak quadratic
Casimir law. The actual angular relation from the earlier D5 fixed
displacement problem gives a different center versus dilute ratio.
This is a continuum k/N comparison, not a claim at finite coupling. -/
namespace AdS5CFT4.Gauge.CenterWall
open Real Filter Set
open scoped Topology
noncomputable section

def fill (θ:ℝ) : ℝ := (θ-sin θ*cos θ)/π

def ratio (θ:ℝ) : ℝ := sin θ^3/(fill θ*(1-fill θ))

theorem dilute_shape :
    Tendsto (fun θ:ℝ=>sin θ^3/(θ-sin θ*cos θ)) (𝓝[>] 0) (𝓝 (3/2)) := by
  have hf (x:ℝ) : HasDerivAt (fun θ=>sin θ^3) (3*sin x^2*cos x) x:=by
    apply ((hasDerivAt_sin x).pow 3).congr_deriv
    norm_num
  have hg (x:ℝ) : HasDerivAt (fun θ=>θ-sin θ*cos θ) (2*sin x^2) x:=by
    apply ((hasDerivAt_id x).sub ((hasDerivAt_sin x).mul (hasDerivAt_cos x))).congr_deriv
    linear_combination (norm:=ring_nf) -(sin_sq_add_cos_sq x)
  have H : Tendsto (fun θ:ℝ=>3/2*cos θ) (𝓝[>] 0) (𝓝 (3/2)):=by
    have a:Continuous (fun θ:ℝ=>3/2*cos θ):=by fun_prop
    simpa using a.continuousAt.continuousWithinAt (s:=Ioi 0) (x:=0) |>.tendsto
  apply HasDerivAt.lhopital_zero_right_on_Ico (b:=π) pi_pos
    (fun x _=>hf x) (fun x _=>hg x)
  · fun_prop
  · fun_prop
  · intro x hx
    have hsin:=sin_pos_of_pos_of_lt_pi hx.1 hx.2
    positivity
  · simp
  · simp
  · apply H.congr'
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with x hx
    have hsin:sin x≠0:=(sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    field_simp

theorem dilute_ratio : Tendsto ratio (𝓝[>] 0) (𝓝 (3*π/2)) := by
  have c:Continuous (fun θ:ℝ=>1-fill θ):=by unfold fill;fun_prop
  have h:Tendsto (fun θ:ℝ=>1-fill θ) (𝓝[>] 0) (𝓝 1):=by
    simpa [fill] using (c.continuousAt (x:=0)).continuousWithinAt.tendsto (s:=Ioi 0)
  have H:=(dilute_shape.const_mul π).div h one_ne_zero
  have eq (θ:ℝ) : ratio θ = π*(sin θ^3/(θ-sin θ*cos θ))/(1-fill θ):=by
    unfold ratio
    rw [div_mul_eq_div_div]
    unfold fill
    rw [div_div_eq_mul_div]
    ring
  convert H using 1
  · ext θ;exact eq θ
  · ring

theorem center_ratio : ratio (π/2)=4 := by
  unfold ratio fill
  rw [sin_pi_div_two,cos_pi_div_two]
  have h:π≠0:=pi_ne_zero
  have H:π/2/π=1/2:=by field_simp
  rw [mul_zero,sub_zero,H]
  norm_num

theorem strong_not_casimir : 3*π/2 ≠ ratio (π/2) := by
  rw [center_ratio]
  have:=pi_gt_three
  linarith

#print axioms dilute_ratio
#print axioms strong_not_casimir
end
end AdS5CFT4.Gauge.CenterWall
