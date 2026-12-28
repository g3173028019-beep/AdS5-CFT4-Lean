import AdS5CFT4.Gauge.VaidyaKGLayer
/-! The true homogeneous shell jump mode, not presumed continuity.
The independent radial traces obey 2r J′+3J=0. Therefore
r√r J is constant throughout the common positive-depth exterior.
Normalizable trace falloff removes this only possible jump mode
and forces both Φ and its true radial derivative to agree.
The existence of arbitrary shell-crossing global solutions is
not asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.VaidyaKG
open Real Set Filter
open scoped Topology
def weightedJump(J:ℝ→ℝ)(r:ℝ):ℝ:=r*sqrt r*J r
theorem weighted_jump_jet {r j:ℝ}{J:ℝ→ℝ}(rp:0<r)(D:HasDerivAt J j r):
    HasDerivAt (weightedJump J) (sqrt r/2*(3*J r+2*r*j)) r:=by
  unfold weightedJump
  have A:= (hasDerivAt_id' r).sqrt rp.ne'
  apply (((hasDerivAt_id' r).fun_mul A).fun_mul D).congr_deriv
  field_simp [(sqrt_pos.mpr rp).ne']
  rw [sq_sqrt rp.le]
  ring
theorem jump_row_equiv {L r J D:ℝ}(lp:0<L)(rp:0<r):
    2*weight L r*D+weightD L r*J=0↔2*r*D+3*J=0:=by
  unfold weight weightD
  have E:2*(r^3/L^3)*D+(3*r^2/L^3)*J=(r^2/L^3)*(2*r*D+3*J):=by ring
  rw [E,mul_eq_zero]
  simp [show r^2/L^3≠0 by positivity]
theorem jump_constant {L H:ℝ}(lp:0<L)(hp:0<H){J D:ℝ→ℝ}
    (jet:∀r>H,HasDerivAt J (D r) r)
    (row:∀r>H,2*weight L r*D r+weightD L r*J r=0)
    (a b:ℝ)(ha:H<a)(hb:H<b):
    weightedJump J a=weightedJump J b:=by
  have K(r:ℝ)(hr:r∈Ioi H):HasDerivAt (weightedJump J) 0 r:=by
    have W:=weighted_jump_jet (hp.trans hr) (jet r hr)
    have E:2*r*D r+3*J r=0:=(jump_row_equiv lp (hp.trans hr)).mp (row r hr)
    apply W.congr_deriv
    rw [show 3*J r+2*r*D r=0 by linarith]
    ring
  exact (isOpen_Ioi.is_const_of_deriv_eq_zero (isPreconnected_Ioi : IsPreconnected (Ioi H))
    (fun r hr=>(K r hr).differentiableAt.differentiableWithinAt) (fun r hr=>(K r hr).deriv) ha hb)
theorem normalizable_jump_zero {L H:ℝ}(lp:0<L)(hp:0<H){J D:ℝ→ℝ}
    (jet:∀r>H,HasDerivAt J (D r) r)
    (row:∀r>H,2*weight L r*D r+weightD L r*J r=0)
    (falloff:Tendsto (weightedJump J) atTop (𝓝 0)):
    ∀r>H,J r=0:=by
  intro r hr
  have A:weightedJump J=ᶠ[atTop] fun _=>weightedJump J r:=by
    filter_upwards [eventually_gt_atTop H] with u hu
    exact jump_constant lp hp jet row u r hu hr
  have B:Tendsto (weightedJump J) atTop (𝓝 (weightedJump J r)):=tendsto_const_nhds.congr' A.symm
  have E:weightedJump J r=0:=tendsto_nhds_unique B falloff
  unfold weightedJump at E
  have P:0<r*sqrt r:=mul_pos (hp.trans hr) (sqrt_pos.mpr (hp.trans hr))
  exact (mul_eq_zero.mp E).resolve_left P.ne'
theorem normalizable_traces_match {L H:ℝ}(lp:0<L)(hp:0<H){plus minus dp dm:ℝ→ℝ}
    (P:∀r>H,HasDerivAt plus (dp r) r)(M:∀r>H,HasDerivAt minus (dm r) r)
    (row:∀r>H,2*weight L r*(dp r-dm r)+weightD L r*(plus r-minus r)=0)
    (falloff:Tendsto (weightedJump (fun r=>plus r-minus r)) atTop (𝓝 0)):
    ∀r>H,plus r=minus r ∧ dp r=dm r:=by
  have Z:=normalizable_jump_zero lp hp (D:=fun r=>dp r-dm r) (J:=fun r=>plus r-minus r)
    (fun r hr=>(P r hr).fun_sub (M r hr)) row falloff
  intro r hr
  have E:plus r=minus r:=sub_eq_zero.mp (Z r hr)
  have A:plus=ᶠ[𝓝 r] minus:=by
    filter_upwards [eventually_gt_nhds hr] with t ht
    exact sub_eq_zero.mp (Z t ht)
  have Q:=A.deriv_eq
  exact ⟨E,((P r hr).deriv.symm.trans Q).trans (M r hr).deriv⟩
#print axioms jump_constant
#print axioms normalizable_traces_match
end AdS5CFT4.Gauge.VaidyaKG
