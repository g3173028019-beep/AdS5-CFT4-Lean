import AdS5CFT4.Gauge.ChemicalProbeRunaway
import AdS5CFT4.Gauge.ChemicalCoulombClassical
/-! Absolute coefficient comparison in the previously established
diagonal Cartan convention g²=2π g_s (equivalently standard
gYM²=4πg_s) and physical D3 separation r=2πα′X.
The two opposite external probe trial contributions are added
only at the fixed-background probe level; no two-brane quantum
backreaction or full charged saddle is inferred.
-/
noncomputable section
namespace AdS5CFT4.Gauge.ChemicalProbe
open Real Filter Set
open scoped Topology
def tension(gs α:ℝ):ℝ:=1/((2*π)^3*gs*α^2)
def braneScale(α:ℝ):ℝ:=2*π*α
theorem actual_diagonal_tension{gs α g:ℝ}(hgs:0<gs)(hα:0<α)(hg:0<g)
    (coupling:g^2=2*π*gs):
    tension gs α*(braneScale α)^2=1/g^2:=by
  unfold tension braneScale
  rw [coupling]
  field_simp [hgs.ne',hα.ne',pi_ne_zero] <;>ring

theorem actual_probe_pair_normalization {gs α g:ℝ}(hgs:0<gs)(hα:0<α)(hg:0<g)
    (coupling:g^2=2*π*gs)(h μ:ℝ):
    Tendsto (fun R=>2*grand (tension gs α) h (braneScale α*R) μ μ/R^2)
      atTop (𝓝 (-μ^2/g^2)):=by
  have S:0<braneScale α:=by unfold braneScale;positivity
  have A:=((actual_grand_limit (tension gs α) h μ).comp (tendsto_id.const_mul_atTop S)).const_mul (2*(braneScale α)^2)
  have J:2*(braneScale α)^2*(-tension gs α*μ^2/2)= -μ^2/g^2:=by
    calc
      _= -(tension gs α*(braneScale α)^2)*μ^2:=by ring
      _=_:=by rw [actual_diagonal_tension hgs hα hg coupling];ring
  rw [J] at A
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  simp only [Function.comp_apply,id_eq]
  field_simp [hr.ne',S.ne'] <;>ring

theorem actual_weak_root_scale(n:ℕ){g:ℝ}(hg:0<g)(μ:ℝ):
    Tendsto (fun R=>AdS5CFT4.Gauge.ChemicalCoulomb.grand g μ
      (fun i=>R*AdS5CFT4.Gauge.ChemicalCoulomb.rootDiag n i) (fun _=>0) (fun _=>0)
      (fun i=>μ*R*AdS5CFT4.Gauge.ChemicalCoulomb.rootDiag n i)/R^2)
        atTop (𝓝 (-μ^2/g^2)):=by
  apply (tendsto_const_nhds (x:= -μ^2/g^2)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  rw [AdS5CFT4.Gauge.ChemicalCoulomb.actual_trial_grand n hg.ne']
  field_simp [hg.ne',hr.ne'] <;>ring
#print axioms actual_diagonal_tension
#print axioms actual_probe_pair_normalization
#print axioms actual_weak_root_scale
end AdS5CFT4.Gauge.ChemicalProbe
