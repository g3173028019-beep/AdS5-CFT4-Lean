import AdS5CFT4.Gauge.CartanVorticalForms
/-! Independent weak-charge extraction from the true non-equal
STU electric potentials and their original radial derivatives.
Hold h=H, Q_i=η² L² c_i² and use nonnegative charge orientation.
Subtract the constant horizon-gauge boundary potential to reach
the regular Lorentzian EF normalizable gauge. The O(η) profile
and derivative converge to the exact phi/phiD used in the local
vorticity calculation, rather than a guessed Maxwell source. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanVortical
open Real Filter Set
open scoped Topology
open AdS5CFT4.Moduli.STU
def weakQ (L:ℝ)(c:Charge)(η:ℝ):Charge:=fun i=>η^2*L^2*(c i)^2
def weakM (L H:ℝ)(c:Charge)(η:ℝ):ℝ:=horizonM (weakQ L c η) H
theorem weak_nonneg (L:ℝ)(c:Charge)(η:ℝ)(i:Fin 3):0≤weakQ L c η i:=by unfold weakQ;positivity
theorem weakM_positive {L H:ℝ}(hp:0<H)(c:Charge)(η:ℝ):0<weakM L H c η:=by
  unfold weakM horizonM
  exact div_pos (Ppos hp (weak_nonneg L c η)) (by positivity)
theorem weakM_zero {L H:ℝ}(hp:0<H)(c:Charge):weakM L H c 0=H^4:=by
  unfold weakM horizonM P B weakQ
  norm_num
  field_simp [hp.ne'] <;>ring
theorem weakM_cont (L H:ℝ)(c:Charge):Continuous (weakM L H c):=by
  unfold weakM horizonM P B weakQ
  fun_prop
def normalizable (L H:ℝ)(c:Charge)(η:ℝ)(i:Fin 3)(r:ℝ):ℝ:=
  A0 (weakQ L c η) (weakM L H c η) L H i r-
   sqrt (weakM L H c η*weakQ L c η i)/L*w (weakQ L c η) H i
theorem weak_sqrt {L H η:ℝ}(lp:0<L)(hp:0<H)(ep:0≤η){c:Charge}(ci:0≤c i):
    sqrt (weakM L H c η*weakQ L c η i)=sqrt (weakM L H c η)*η*L*c i:=by
  unfold weakQ
  rw [show weakM L H c η*(η^2*L^2*c i^2)=weakM L H c η*(η*L*c i)^2 by ring,
    sqrt_mul (weakM_positive hp c η).le,sqrt_sq (by positivity)]
  ring
theorem actual_weak_value {L H η r:ℝ}(lp:0<L)(hp:0<H)(ep:0<η){c:Charge}(ci:0≤c i):
    normalizable L H c η i r/η= -sqrt (weakM L H c η)*c i*w (weakQ L c η) r i:=by
  unfold normalizable A0
  rw [weak_sqrt lp hp ep.le ci]
  field_simp [lp.ne',ep.ne'] <;>ring
theorem actual_weak_deriv {L H η r:ℝ}(lp:0<L)(hp:0<H)(ep:0<η){c:Charge}(ci:0≤c i):
    ED (weakQ L c η) (weakM L H c η) L r i/η=2*r*sqrt (weakM L H c η)*c i*(w (weakQ L c η) r i)^2:=by
  unfold ED
  rw [weak_sqrt lp hp ep.le ci]
  field_simp [lp.ne',ep.ne'] <;>ring
theorem weak_w_cont {L r:ℝ}(rp:0<r)(c:Charge)(i:Fin 3):
    Continuous (fun η=>w (weakQ L c η) r i):=by
  change Continuous (fun η:ℝ=>(r^2+η^2*L^2*(c i)^2)⁻¹)
  exact (show Continuous (fun η:ℝ=>r^2+η^2*L^2*(c i)^2) by fun_prop).inv₀ (fun η=>by positivity)
theorem weak_w_zero (L r:ℝ)(c:Charge)(i:Fin 3):
    w (weakQ L c 0) r i=1/r^2:=by simp [w,B,weakQ]
theorem actual_weak_limit {L H r:ℝ}(lp:0<L)(hp:0<H)(rp:0<r){c:Charge}(ci:0≤c i):
    Tendsto (fun η=>normalizable L H c η i r/η) (𝓝[>] (0:ℝ)) (𝓝 (-phi H (c i) r)) ∧
    Tendsto (fun η=>ED (weakQ L c η) (weakM L H c η) L r i/η) (𝓝[>] (0:ℝ)) (𝓝 (-phiD H (c i) r)):=by
  have M:Continuous (fun η=>sqrt (weakM L H c η)) := (weakM_cont L H c).sqrt
  have W:=weak_w_cont (L:=L) rp c i
  have A:ContinuousAt (fun η=> -sqrt (weakM L H c η)*c i*w (weakQ L c η) r i) 0:=
    ((M.neg.mul_const (c i)).mul W).continuousAt
  have B:ContinuousAt (fun η=>2*r*sqrt (weakM L H c η)*c i*(w (weakQ L c η) r i)^2) 0:=
    (((M.const_mul (2*r)).mul_const (c i)).mul (W.pow 2)).continuousAt
  have Z:sqrt (weakM L H c 0)=H^2:=by rw [weakM_zero hp,show H^4=(H^2)^2 by ring,sqrt_sq (sq_nonneg H)]
  constructor
  · have E: -sqrt (weakM L H c 0)*c i*w (weakQ L c 0) r i= -phi H (c i) r:=by
      rw [Z,weak_w_zero];unfold phi;ring
    have A':=A.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rw [E] at A'
    apply A'.congr'
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (actual_weak_value lp hp hη ci).symm
  · have E:2*r*sqrt (weakM L H c 0)*c i*(w (weakQ L c 0) r i)^2= -phiD H (c i) r:=by
      rw [Z,weak_w_zero];unfold phiD;field_simp [rp.ne'] <;>ring
    have B':=B.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rw [E] at B'
    apply B'.congr'
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (actual_weak_deriv lp hp hη ci).symm
#print axioms actual_weak_limit
end AdS5CFT4.Gauge.CartanVortical
