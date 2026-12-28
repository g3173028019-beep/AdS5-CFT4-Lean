import AdS5CFT4.Gauge.CurrentCylinderProjection
import AdS5CFT4.Protected.RCurrentNormalization
/-! Selected physical global longitudinal-current spectral identity:
real CFT polar projection at separated Euclidean time equals
the convergent actual bulk Maxwell normal-mode sum with independently
measured source coupling. Not a full tensor correlator or analytic
continuation to a global retarded boundary-value problem. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder
open Real Filter
open scoped Topology
open AdS5CFT4.Gauge.GlobalMaxwell (angularEigen)
open AdS5CFT4.Gauge.GlobalMaxwell.ChargeResidue (poleWeight true_charge_weight)
open AdS5CFT4.Protected.KK.RVector (inverseCoupling physical_source)
open AdS5CFT4.Protected.Witten.RCurrent (freeCJ)

lemma actual_radial_time {s:ℝ}(sp:0<s):
    let r:=exp (-s)
    0<r ∧ r<1 ∧ 1<cosh s ∧ 2*cosh s*r=1+r^2:=by
  dsimp only
  have rp:0<exp (-s):=exp_pos _
  have rh:exp (-s)<1:=exp_lt_one_iff.mpr (by linarith)
  have H:2*cosh s*exp (-s)=1+exp (-s)^2:=by
    have A:exp s*exp (-s)=1:=by rw [←exp_add,add_neg_cancel,exp_zero]
    rw [cosh_eq]
    linear_combination A
  refine ⟨rp,rh,?_,H⟩
  have E:0<(exp (-s)-1)^2:=sq_pos_of_ne_zero (sub_ne_zero.mpr rh.ne)
  nlinarith

theorem true_CFT_projected_kernel {s:ℝ}(sp:0<s)(C:ℝ)(l:ℕ):
    projection C (cosh s) l=
      C*π^2*((l:ℝ)*(l+2))/6*exp (-s)^(l+2)/(1-exp (-s)^2):=by
  obtain ⟨rp,rh,cp,H⟩:=actual_radial_time sp
  exact physical_projected_charge rp rh cp H C l

lemma weight_geometric {r:ℝ}(rp:0<r)(rh:r<1)(a:ℝ)(l:ℕ):
    HasSum (fun n=>a*r^(l+2+2*n)) (a*r^(l+2)/(1-r^2)):=by
  have H:=((hasSum_geometric_of_lt_one (show 0≤r^2 by positivity)
    (show r^2<1 by nlinarith [sq_nonneg (r-1)])).mul_left (a*r^(l+2)))
  convert H using 1
  · funext n;rw [pow_add,pow_mul];ring
  · rw [div_eq_mul_inv]

theorem measured_charge_dictionary {L g2 s:ℝ}(lp:0<L)(gp:0<g2)(sp:0<s)(l:ℕ)(hl:1≤l):
    HasSum (fun n=>poleWeight L g2 l n*exp (-s)^(l+2+2*n))
      (projection (6*L/(π^2*g2)) (cosh s) l):=by
  obtain ⟨rp,rh,cp,H⟩:=actual_radial_time sp
  simp_rw [true_charge_weight lp gp l _ hl]
  rw [true_CFT_projected_kernel sp]
  have E:(6*L/(π^2*g2))*π^2*((l:ℝ)*(l+2))/6=L/g2*angularEigen true l:=by
    simp [angularEigen]
    field_simp [pi_ne_zero,gp.ne'] <;>ring
  rw [E]
  exact weight_geometric rp rh _ l

theorem physical_D3_CFT_charge {gs α L G10 G r s:ℝ}(hg:0<gs)(ha:0<α)(lp:0<L)(ht:0<G10)
    (hG:0<G)(hr:0<r)(sp:0<s)(N:ℕ)(hn:0<N)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G)(l:ℕ)
    (hl:1≤l):
    HasSum (fun n=>poleWeight L (L/inverseCoupling L G) l n*exp (-s)^(l+2+2*n))
      (projection (freeCJ (N^2)) (cosh s) l):=by
  have U:=physical_source hg ha lp ht hG hr N flux iib red
  have gp : 0 < inverseCoupling L G:=by rw [U.1];positivity
  have H:=measured_charge_dictionary lp (div_pos lp gp) sp l hl
  have E:6*L/(π^2*(L/inverseCoupling L G))=freeCJ (N^2):=by
    rw [freeCJ]
    push_cast
    rw [←U.2]
    field_simp [lp.ne',gp.ne',pi_ne_zero] <;>ring
  rw [E] at H
  exact H

/-- Finite SU(N) free Wick coefficient differs by one adjoint unit.
The selected cylinder density sum is linear in the actual C_J. -/
theorem free_U_SU_charge_difference {s:ℝ}(sp:0<s)(N:ℕ)(hn:0<N)(l:ℕ):
    projection (freeCJ (N^2)) (cosh s) l-
      projection (freeCJ (N^2-1)) (cosh s) l=
        ((l:ℝ)*(l+2))/(8*π^2)*exp (-s)^(l+2)/(1-exp (-s)^2):=by
  rw [true_CFT_projected_kernel sp,true_CFT_projected_kernel sp,freeCJ,freeCJ]
  have H:1≤N^2:=Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hn.ne')
  rw [Nat.cast_sub H]
  push_cast
  have R:0<1-exp (-s)^2:=by
    have A:0<exp (-s):=exp_pos _
    have B:exp (-s)<1:=exp_lt_one_iff.mpr (by linarith)
    nlinarith
  field_simp [pi_ne_zero,R.ne'] <;>ring
#print axioms measured_charge_dictionary
#print axioms physical_D3_CFT_charge
#print axioms free_U_SU_charge_difference
end AdS5CFT4.Gauge.CurrentCylinder
