import AdS5CFT4.Localization.NearBPSCuspCutoff
import AdS5CFT4.Localization.DefectResponse
/-! Finite-N DGRT area prescription (31), with the actual cutoff
geometry above and actual SU circular matrix observable. Take the
real area derivative at epsilon=0, retaining the full compact
profile integral. The external local defect Ward formula (47)
has coefficient Phi multiplying the identical compact integral;
BPS constant-angle cancellation fixes its value uniquely.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.NearBPSCusp
def factor(φ:ℝ):ℝ:=1-φ^2/π^2
def effective(lam φ:ℝ):ℝ:=lam*factor φ
def H(N:ℕ)(lam φ:ℝ):ℝ:=2*φ/factor φ*circleResponse (circleSU N) (effective lam φ)
lemma factor_pos{φ:ℝ}(P:|φ|<π):0<factor φ:=by
  unfold factor
  have E':|φ|^2<π^2:=pow_lt_pow_left₀ P (abs_nonneg φ) (by decide:2≠0)
  have E:φ^2<π^2:=by simpa [sq_abs] using E'
  have J:= (div_lt_one (sq_pos_of_pos pi_pos)).2 E
  linarith
def areaCoupling(lam A:ℝ):ℝ:=4*lam*A*(4*π-A)/(4*π)^2
def variedCoupling(N:ℕ)(lam φ ε:ℝ):ℝ:=areaCoupling lam (movedArea N φ ε)
lemma area_base(n:ℕ)(lam φ:ℝ):variedCoupling n lam φ 0=effective lam φ:=by
  unfold variedCoupling areaCoupling effective factor
  rw [actual_moved_area,zero_mul,sub_zero]
  field_simp [pi_ne_zero]
  ring
lemma area_jet(n:ℕ)(lam φ:ℝ):
    HasDerivAt (variedCoupling n lam φ) (-(lam*φ/π^2)*profileArea n) 0:=by
  have A:=moved_area_jet n φ
  have C:=(((A.const_mul (4*lam)).fun_mul (A.const_sub (4*π))).div_const ((4*π)^2))
  convert C using 1
  · rfl
  · rw [actual_moved_area,zero_mul,sub_zero]
    field_simp [pi_ne_zero]
    ring
lemma actual_log_circle_jet{N:ℕ}(N0:0<N){lam:ℝ}(L:0<lam):
    HasDerivAt (fun lam↦log (circleSU N lam)) (deriv (fun lam↦log (circleSU N lam)) lam) lam:=by
  have A:0<lam/(4*(N:ℝ)):=by positivity
  have J:=(sourceSULogSlope N0 A).comp lam ((hasDerivAt_id' lam).div_const (4*N:ℝ))
  have E:(fun l:ℝ↦log (circleSU N l)) =ᶠ[𝓝 lam]
      ((fun z:ℝ↦log (exp (-z/(2*N))*sourceLoop N z)) ∘ fun l:ℝ↦l/(4*N)):=by
    filter_upwards [lt_mem_nhds L] with l L'
    rw [circleSU_eq N0 l L'.le]
    rfl
  have D:=J.congr_of_eventuallyEq E
  rw [D.deriv]
  exact D
def variedLog(N n:ℕ)(lam φ ε:ℝ):ℝ:=log (circleSU N (variedCoupling n lam φ ε))
theorem actual_log_wedge_jet{N:ℕ}(N0:0<N)(n:ℕ){lam φ:ℝ}(L:0<lam)(P:|φ|<π):
    HasDerivAt (variedLog N n lam φ) (-H N lam φ*profileArea n) 0:=by
  have F:=factor_pos P
  have A:=area_jet n lam φ
  have B:0<variedCoupling n lam φ 0:=by rw [area_base];exact mul_pos L F
  have J:=(actual_log_circle_jet N0 B).comp 0 A
  convert J using 1
  · rfl
  · rw [area_base]
    unfold H circleResponse effective
    field_simp [F.ne',pi_ne_zero]
/-- Input: actual local Ward coefficient Phi on the BPS undeformed
cylinder; the displacement term D+Phi cancels. The compact identity
uses the true scalar-angle derivative and exact integration by parts,
not approximating sigma by one near the poles. -/
theorem scalar_readout{N:ℕ}(N0:0<N){lam φ Phi:ℝ}(L:0<lam)(P:|φ|<π)
    (Ward:∀n:ℕ,deriv (variedLog N n lam φ) 0=Phi*profileWard n):
    Phi= -H N lam φ:=by
  have A:Tendsto (fun n:ℕ↦Phi*profileWard n) atTop (𝓝 (Phi*2)):=strict_Ward_limit.const_mul Phi
  have B:Tendsto (fun n:ℕ↦ -H N lam φ*profileArea n) atTop (𝓝 (-H N lam φ*2)):=profile_limit.const_mul _
  have E(n:ℕ):Phi*profileWard n= -H N lam φ*profileArea n:=by
    rw [←Ward n,(actual_log_wedge_jet N0 n L P).deriv]
  simp_rw [E] at A
  linarith [tendsto_nhds_unique A B]
#print axioms actual_log_wedge_jet
#print axioms scalar_readout
end AdS5CFT4.Localization.NearBPSCusp
