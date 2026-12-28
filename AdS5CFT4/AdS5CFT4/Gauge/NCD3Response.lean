import AdS5CFT4.Gauge.NCD3Volume
/-! Selected original static h01 graviton scalar channel of
Maldacena--Russo Eq.(4.1)--(4.5), hep-th/9908134v3. The linearized
IIB decoupling of this sector (extremal, t/x1 independent, remaining
fluctuations zero) is the explicit physical input. The original
string-frame dilaton-weighted operator is evaluated with all ten
metric factors and the actual inverse. -/
noncomputable section
namespace AdS5CFT4.Gauge.NCD3
open Real Matrix Filter Set
open scoped Topology
def weight(gs K β H u:ℝ):ℝ:=stringVolume K β H u/(closedgs gs β u)^2
def radialWeight(gs K β H u:ℝ):ℝ:=weight gs K β H u*inverseDiag K β H u 4
def transverseWeight(gs K β H u:ℝ):ℝ:=weight gs K β H u*inverseDiag K β H u 2
def ordinaryWeight(gs K β H u:ℝ):ℝ:=weight gs K β H u*inverseDiag K β H u 1
theorem actual_weight {gs K H u:ℝ}(gp:0<gs)(kp:0<K)(hp:0≤H)(up:H<u)(β:ℝ):
    weight gs K β H u=K^5*u^3/gs^2:=by
  unfold weight closedgs
  rw [physical_volume kp hp up,mul_pow,sq_sqrt (hpos β u).le]
  field_simp [gp.ne',(hpos β u).ne']
theorem actual_operator_weights {gs K H u:ℝ}(gp:0<gs)(kp:0<K)(hp:0≤H)(up:H<u)(β:ℝ):
    radialWeight gs K β H u=K^4/gs^2*(u^5*black H u) ∧
    transverseWeight gs K β H u=K^4/gs^2*(u*(1+β^2*u^4))∧
    ordinaryWeight gs K β H u=K^4/gs^2*u:=by
  have U:=hp.trans_lt up
  have P:0<1+β^2*u^4:=by positivity
  constructor
  · unfold radialWeight
    rw [actual_weight gp kp hp up]
    norm_num [inverseDiag]
    field_simp [gp.ne',kp.ne'] <;>ring
  · constructor
    · unfold transverseWeight
      rw [actual_weight gp kp hp up]
      norm_num [inverseDiag,hfun]
      field_simp [gp.ne',kp.ne',U.ne',P.ne'] <;>ring
    · unfold ordinaryWeight
      rw [actual_weight gp kp hp up]
      norm_num [inverseDiag]
      field_simp [gp.ne',kp.ne',U.ne'] <;>ring
theorem actual_static_radial_eq {gs K H u:ℝ}(gp:0<gs)(kp:0<K)(hp:0≤H)(up:H<u)(β k:ℝ)
    (φ:ℝ→ℝ)(diff:DifferentiableAt ℝ (deriv φ) u):
    deriv (fun r=>radialWeight gs K β H r*deriv φ r) u-
      k^2*transverseWeight gs K β H u*φ u =
    (K^4/gs^2)*(deriv (fun r=>r^5*black H r*deriv φ r) u-
      k^2*u*(1+β^2*u^4)*φ u):=by
  have J:∀ᶠ r in 𝓝 u,radialWeight gs K β H r*deriv φ r=
      (K^4/gs^2)*(r^5*black H r*deriv φ r):=by
    filter_upwards [(isOpen_Ioi.mem_nhds (show u∈Ioi H from up))] with r hr
    rw [(actual_operator_weights gp kp hp (show H<r from hr) β).1];ring
  have D:DifferentiableAt ℝ (fun r=>r^5*black H r*deriv φ r) u:=by
    have U:=hp.trans_lt up
    have B:DifferentiableAt ℝ (black H) u:=by unfold black;fun_prop (disch := positivity)
    exact (((differentiableAt_id.pow 5).mul B).mul diff)
  have E:HasDerivAt (fun r=>radialWeight gs K β H r*deriv φ r)
      ((K^4/gs^2)*deriv (fun r=>r^5*black H r*deriv φ r) u) u:=
    (D.hasDerivAt.const_mul _).congr_of_eventuallyEq J
  rw [E.deriv,(actual_operator_weights gp kp hp up β).2.1]
  ring
theorem original_MR_equation {gs K u:ℝ}(gp:0<gs)(kp:0<K)(up:0<u)(β k:ℝ)
    (φ:ℝ→ℝ)(diff:DifferentiableAt ℝ (deriv φ) u):
    deriv (fun r=>radialWeight gs K β 0 r*deriv φ r) u-
      k^2*transverseWeight gs K β 0 u*φ u=0 ↔
    deriv (fun r=>r^5*deriv φ r) u/u^5-k^2*(1/u^4+β^2)*φ u=0:=by
  rw [actual_static_radial_eq gp kp (le_refl 0) up β k φ diff]
  have A:∀ r:ℝ,black 0 r=1:=by intro r;simp [black]
  simp_rw [A,mul_one]
  have B:K^4/gs^2≠0:=by positivity
  rw [mul_eq_zero,or_iff_right B]
  constructor <;>intro H
  · field_simp [up.ne'] at *
    linear_combination H
  · field_simp [up.ne'] at H ⊢
    linear_combination H
#print axioms actual_operator_weights
#print axioms actual_static_radial_eq
#print axioms original_MR_equation
end AdS5CFT4.Gauge.NCD3
