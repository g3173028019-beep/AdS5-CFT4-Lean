import AdS5CFT4.Gauge.BjorkenSTUState
import Mathlib.Analysis.ODE.ExistUnique
/-! First-gradient charged Bjorken late clock x=τ^(-2/3).
At fixed three comoving charges J_i, let Y=τ s. The nonsingular
ODE Y_x=-Y/(2π T₀(Y,J)) on the low-charge branch has a genuine
local positive solution through x=0 by Picard–Lindelöf. A positive
distance to the unstable branch is an explicit local condition. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
def stuLateRHS (L:ℝ) (j:Charge) (s:ℝ):ℝ:=-s/(2*Real.pi*stuTemp L s j)
theorem stuEnergy0_smooth (j:Charge) {s:ℝ} (sp:0<s):
    ContDiffAt ℝ 1 (fun y=>energy0 y j) s:=by
  have A(i:Fin 3):ContDiffAt ℝ 1 (fun y:ℝ=>Real.log (y^2+j i^2)) s:=
    ((contDiffAt_id.pow 2).add contDiffAt_const).log (show s^2+j i^2≠0 by positivity)
  have C:ContDiffAt ℝ 1 (fun y:ℝ=>Real.log y) s:=contDiffAt_id.log sp.ne'
  unfold energy0
  exact (((((A 0).add (A 1)).add (A 2)).sub (contDiffAt_const.mul C)).div_const 3).exp
theorem stuFactor_smooth (j:Charge) {s:ℝ} (sp:0<s):
    ContDiffAt ℝ 1 (fun y=>stuFactor y j) s:=by
  have A(i:Fin 3):ContDiffAt ℝ 1 (fun y:ℝ=>y^2/(y^2+j i^2)) s:=
    (contDiffAt_id.pow 2).div ((contDiffAt_id.pow 2).add contDiffAt_const) (by positivity)
  unfold stuFactor
  exact (((A 0).add (A 1)).add (A 2)).sub contDiffAt_const
theorem stuTemp_smooth {L s:ℝ} (lp:0<L) (sp:0<s) (j:Charge):
    ContDiffAt ℝ 1 (fun y=>stuTemp L y j) s:=by
  unfold stuTemp
  exact ((stuEnergy0_smooth j sp).mul (stuFactor_smooth j sp)).div
    (contDiffAt_const.mul contDiffAt_id) (show 2*Real.pi*L^2*s≠0 by positivity [Real.pi_pos])
theorem stuLate_smooth {L s:ℝ} (lp:0<L) (sp:0<s) (j:Charge) (jp:∀i,0≤j i) (js:∀i,j i<s):
    ContDiffAt ℝ 1 (stuLateRHS L j) s:=by
  unfold stuLateRHS
  exact contDiffAt_id.neg.div (contDiffAt_const.mul (stuTemp_smooth lp sp j))
    (show 2*Real.pi*stuTemp L s j≠0 by positivity [Real.pi_pos,stu_positive_low lp sp j jp js])
theorem charged_late_solution {L s:ℝ} (lp:0<L) (sp:0<s) (j:Charge) (jp:∀i,0≤j i) (js:∀i,j i<s):
    ∃Y:ℝ→ℝ,Y 0=s ∧ ∃δ:ℝ,0<δ ∧ ∀x∈Ioo (-δ) δ,
      0<Y x ∧ (∀i:Fin 3,j i<Y x) ∧ HasDerivAt Y (stuLateRHS L j (Y x)) x:=by
  obtain ⟨Y,Y0,ε,ep,D⟩:=(stuLate_smooth lp sp j jp js).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have d(x:ℝ)(hx:x∈Ioo (-ε) ε):HasDerivAt Y (stuLateRHS L j (Y x)) x:=D x (by simpa using hx)
  have C:ContinuousAt Y 0:=(d 0 ⟨by linarith,ep⟩).continuousAt
  have P0:∀ᶠ x in 𝓝 (0:ℝ),0<Y x:=C.tendsto.eventually (Ioi_mem_nhds (by rw [Y0];exact sp))
  have Pi(i:Fin 3):∀ᶠ x in 𝓝 (0:ℝ),j i<Y x:=C.tendsto.eventually (Ioi_mem_nhds (by rw [Y0];exact js i))
  have P:∀ᶠ x in 𝓝 (0:ℝ),0<Y x ∧ ∀i:Fin 3,j i<Y x:=by
    filter_upwards [P0,Pi 0,Pi 1,Pi 2] with x a b c e
    exact ⟨a,fun i=>by fin_cases i <;>assumption⟩
  obtain ⟨r,rp,R⟩:=Metric.eventually_nhds_iff.mp P
  let δ:=min ε r
  have dp:0<δ:=lt_min ep rp
  refine ⟨Y,Y0,δ,dp,?_⟩
  intro x hx
  have A:x∈Ioo (-ε) ε:=⟨by linarith [min_le_left ε r,hx.1],hx.2.trans_le (min_le_left _ _)⟩
  have X:dist x 0<r:=by rw [Real.dist_eq,sub_zero,abs_lt];constructor<;>linarith [min_le_right ε r,hx.1,hx.2]
  exact ⟨(R X).1,(R X).2,d x A⟩
#print axioms stuLate_smooth
#print axioms charged_late_solution
end AdS5CFT4.Gauge.Bjorken
