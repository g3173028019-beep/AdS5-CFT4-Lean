import AdS5CFT4.Protected.ScalarKLRetardedSubtracted
import AdS5CFT4.Protected.ScalarKLBulkNorm

/-! Absolute absorption coefficient of the independent standard
and BF-logarithmic scalar kinetic boundary response. Do not
substitute Δ=2 into the standard branch. The overall gravitational
kinetic coefficient remains an explicit external multiplier. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open Real Complex Filter Set
open scoped Topology

theorem standard_absorption(n:ℕ)(d M s:ℝ)(hd:2<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>standardCoeff d*(-2*(retardedPhysical n d M s e).im))
      (𝓝[>] 0) (𝓝 (2*π*bulkDensity d s)):=by
  have H:=((actual_retarded_absorption n d M s (by linarith) hn hM hs).1).const_mul (standardCoeff d)
  simpa only [bulkDensity,mul_left_comm,mul_comm,mul_assoc] using H
theorem BF_absorption(n:ℕ)(M s:ℝ)(hn:0<n)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>bfCoeff*(-2*(retardedPhysical n 2 M s e).im))
      (𝓝[>] 0) (𝓝 π):=by
  have H:=((actual_retarded_absorption n 2 M s (by norm_num) (by exact_mod_cast (show 2<n+2 by omega)) hM hs).1).const_mul bfCoeff
  have E:bfCoeff*(2*π*density 2 s)=π:=by
    have J:=BF_spectral s hs
    unfold bfDensity at J
    calc _=2*π*(bfCoeff*density 2 s):=by ring
         _=_:=by rw [J];ring
  rwa [E] at H
theorem massless_absorption(n:ℕ)(M s:ℝ)(hn:2<n)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>standardCoeff 4*(-2*(retardedPhysical n 4 M s e).im))
      (𝓝[>] 0) (𝓝 (π*s^2/4)):=by
  have H:=standard_absorption n 4 M s (by norm_num) (by exact_mod_cast (show 4<n+2 by omega)) hM hs
  rw [massless_bulk_spectral,show 2*π*(s^2/8)=π*s^2/4 by ring] at H
  exact H
#print axioms BF_absorption
#print axioms massless_absorption
end AdS5CFT4.Protected.ScalarKL
