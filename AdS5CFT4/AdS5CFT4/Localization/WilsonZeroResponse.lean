import AdS5CFT4.Localization.WilsonZeroPole
import AdS5CFT4.Localization.DefectResponse
/-! Restrict the true analytic continuation to the positive-real source.
The real derivative is precisely the measured logarithmic circle response,
prior to the separate physical near-BPS/Bremsstrahlung Ward identity. -/
noncomputable section
open Real Complex Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros
theorem circle_pos(n:ℕ){lam:ℝ}(L:0≤lam):0<circleSU (n+1) lam:=by
  rw [circleSU_eq (Nat.succ_pos _) lam L]
  exact mul_pos (Real.exp_pos _) (sourceLoop_positive (Nat.succ_pos _) (by positivity))
set_option maxHeartbeats 300000 in
theorem physical_response(n:ℕ){lam:ℝ}(L:0<lam):
    (response n (lam:ℂ)).re=circleResponse (circleSU (n+1)) lam:=by
  have H:HasDerivAt (fun x:ℝ↦(W n (x:ℂ)).re) (D n (lam:ℂ)).re lam:=
    (derives n (lam:ℂ)).real_of_complex
  have E:(fun x:ℝ↦(W n (x:ℂ)).re)=ᶠ[𝓝 lam] circleSU (n+1):=by
    filter_upwards [lt_mem_nhds L] with x X
    have Q:=congrArg Complex.re (measured n X.le)
    simpa only [circleSU,Complex.ofReal_re,Nat.cast_succ] using Q
  have A:HasDerivAt (circleSU (n+1)) (D n (lam:ℂ)).re lam:=H.congr_of_eventuallyEq E.symm
  have P:circleSU (n+1) lam≠0:=(circle_pos n L.le).ne'
  have J:HasDerivAt (fun x↦Real.log (circleSU (n+1) x)) ((D n (lam:ℂ)).re/circleSU (n+1) lam) lam:=A.log P
  unfold response circleResponse
  have M:W n (lam:ℂ)=(circleSU (n+1) lam:ℂ):=by
    simpa only [circleSU,Nat.cast_succ] using measured n L.le
  rw [(derives n (lam:ℂ)).deriv,M,J.deriv]
  rw [show (lam:ℂ)/(2*(π:ℂ)^2)=((lam/(2*π^2):ℝ):ℂ) by push_cast;rfl]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.div_ofReal_re]
theorem analytic_response {n:ℕ}{z:ℂ}(H:W n z≠0):AnalyticAt ℂ (response n) z:=by
  unfold response
  exact (show AnalyticAt ℂ (fun z:ℂ↦z/(2*(π:ℂ)^2)) z by fun_prop).mul
    (((entire_W n z).deriv).div (entire_W n z) H)
#print axioms physical_response
#print axioms analytic_response
end AdS5CFT4.Localization.WilsonZeros
