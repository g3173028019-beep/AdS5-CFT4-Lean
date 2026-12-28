import AdS5CFT4.Gauge.CurrentCylinderMixedProjection
/-! Measured selected mixed cylinder spectral coefficients. The
derivative of the actual charge projection is computed from its
closed separated-time expression, and an independently convergent
geometric first moment supplies the true extra frequency factor.
Physical bulk mixed flux is the earlier −iω/λ charge mode. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder
open Real Filter Set
open scoped Topology
open AdS5CFT4.Gauge.GlobalMaxwell (angularEigen frequency)
open AdS5CFT4.Gauge.GlobalMaxwell.ChargeResidue (poleWeight true_charge_weight)
open AdS5CFT4.Protected.KK.RVector (inverseCoupling physical_source)
open AdS5CFT4.Protected.Witten.RCurrent (freeCJ)

def amplitude(C:ℝ)(l:ℕ):ℝ:=C*π^2*((l:ℝ)*(l+2))/6
def timeFactor(r:ℝ)(l:ℕ):ℝ:=
    r^(l+2)*(((l:ℝ)+2)/(1-r^2)+2*r^2/(1-r^2)^2)

theorem actual_charge_time_derivative {s:ℝ}(sp:0<s)(C:ℝ)(l:ℕ):
    HasDerivAt (fun t=>projection C (cosh t) l) (-amplitude C l*timeFactor (exp (-s)) l) s:=by
  obtain ⟨rp,rh,cp,H⟩:=actual_radial_time sp
  have d:0<1-exp (-s)^2:=by nlinarith
  have rD:HasDerivAt (fun t:ℝ=>exp (-t)) (-exp (-s)) s:=by
    simpa using ((hasDerivAt_id s).neg).exp
  have Q:HasDerivAt (fun t:ℝ=>1-exp (-t)^2) (2*exp (-s)^2) s:=by
    convert (hasDerivAt_const s (1:ℝ)).sub (rD.pow 2) using 1 <;> first | rfl | ring
  have N:HasDerivAt (fun t:ℝ=>amplitude C l*exp (-t)^(l+2))
      (-(amplitude C l*((l:ℝ)+2)*exp (-s)^(l+2))) s:=by
    convert (rD.pow (l+2)).const_mul (amplitude C l) using 1
    · simp only [Nat.cast_add,Nat.cast_ofNat,show l+2-1=l+1 by omega,pow_succ _ (l+1)]
      ring
  have J:=N.div Q d.ne'
  apply (J.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [Ioi_mem_nhds sp] with t ht
    exact true_CFT_projected_kernel ht C l
  · unfold timeFactor
    field_simp [d.ne'] <;>ring

theorem physical_mixed_projection {s:ℝ}(sp:0<s)(C:ℝ)(l:ℕ)(hl:1≤l):
    mixedProjection C s l=C*π^2/6*timeFactor (exp (-s)) l:=by
  have P:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
  apply mul_left_cancel₀ (show (l:ℝ)*(l+2)≠0 by positivity)
  rw [actual_projected_Ward sp C l hl,(actual_charge_time_derivative sp C l).deriv]
  unfold amplitude
  ring

theorem frequency_sum {r:ℝ}(rp:0<r)(rh:r<1)(l:ℕ):
    HasSum (fun n=>frequency true l n*r^(l+2+2*n)) (timeFactor r l):=by
  have z0:0≤r^2:=by positivity
  have z1:r^2<1:=by nlinarith
  have A:=((hasSum_geometric_of_lt_one z0 z1).mul_left ((l:ℝ)+2))
  have B:HasSum (fun n:ℕ=>(n:ℝ)*(r^2)^n) (r^2/(1-r^2)^2):=
    hasSum_coe_mul_geometric_of_norm_lt_one (by simpa [norm_of_nonneg z0] using z1)
  have J:=(A.add (B.mul_left 2)).mul_left (r^(l+2))
  convert J using 1
  · funext n
    rw [pow_add,pow_mul]
    simp [frequency,AdS5CFT4.Moduli.GlobalKG.omega,AdS5CFT4.Gauge.GlobalMaxwell.effectiveD]
    ring
  · unfold timeFactor
    ring

theorem measured_mixed_dictionary {L g2 s:ℝ}(lp:0<L)(gp:0<g2)(sp:0<s)(l:ℕ)(hl:1≤l):
    HasSum (fun n=>frequency true l n/angularEigen true l*poleWeight L g2 l n*exp (-s)^(l+2+2*n))
      (mixedProjection (6*L/(π^2*g2)) s l):=by
  obtain ⟨rp,rh,_,_⟩:=actual_radial_time sp
  have P:0<angularEigen true l:=by
    simp [angularEigen]
    have p:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
    positivity
  rw [physical_mixed_projection sp _ l hl]
  have J:=(frequency_sum rp rh l).mul_left (L/g2)
  convert J using 1
  · funext n
    rw [true_charge_weight lp gp l n hl]
    field_simp [P.ne',gp.ne'] <;>ring
  · field_simp [pi_ne_zero,gp.ne'] <;>ring
#print axioms actual_charge_time_derivative
#print axioms physical_mixed_projection
#print axioms measured_mixed_dictionary
end AdS5CFT4.Gauge.CurrentCylinder
