import AdS5CFT4.SUSY.ColliderEulerMoment
import AdS5CFT4.SUSY.ColliderShockHessian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Restored selected worldsheet correction to the angular energy correlator
The original circle two-vertex contraction (CP3 ColliderClosedStringCircle)
is Γ(1+s)/Γ(1+s/2)². The Euler product bounds in CP3 ColliderEulerMoment
give its genuine quadratic jet, not a formal small-momentum expansion at
each position. The actual hyperbolic shock Hessian is connected with this
jet. Energy conservation fixes the angle-independent part, giving
6π² α′²/R⁴(cos²χ−1/3) in the relative EEC correction. The stated
massless closed-string ground-state/worldsheet input is essential.
Hofman–Maldacena arXiv:0803.1467, equations (4.7–9). -/
open Real Filter Finset Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.ColliderString
theorem gamma_jet:Tendsto (fun s:ℝ↦log (amplitude s)/s^2) (𝓝[≠] (0:ℝ)) (𝓝 (π^2/24)):=by
  have L:ContinuousAt lower 0:=by unfold lower;fun_prop (disch:=norm_num)
  have U:ContinuousAt upper 0:=by unfold upper;fun_prop (disch:=norm_num)
  have LL:=(((L.tendsto).mul_const (π^2/6)).mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ)≤𝓝 0))
  have UU:=(((U.tendsto).mul_const (π^2/6)).mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ)≤𝓝 0))
  have Lo:Tendsto (fun s↦lower s*(π^2/6)) (𝓝[≠] 0) (𝓝 (π^2/24)):=by
    convert LL using 2;simp [lower];ring
  have Up:Tendsto (fun s↦upper s*(π^2/6)) (𝓝[≠] 0) (𝓝 (π^2/24)):=by
    convert UU using 2;simp [upper];ring
  have A:ContinuousAt (fun s:ℝ↦|s|) 0:=continuous_abs.continuousAt
  have sm:∀ᶠ s:ℝ in 𝓝 0,|s|<1/2:=A.tendsto.eventually (isOpen_Iio.mem_nhds (show |(0:ℝ)|∈Iio (1/2:ℝ) by norm_num))
  have small:∀ᶠ s:ℝ in 𝓝[≠] 0,|s|≤1/2:=(sm.filter_mono nhdsWithin_le_nhds).mono (fun _ h↦h.le)

  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Lo Up
  · filter_upwards [small,self_mem_nhdsWithin] with s h n
    rw [le_div_iff₀ (sq_pos_of_ne_zero n)];linear_combination (norm:=ring_nf) (gamma_bounds h).1 <;>norm_num
  · filter_upwards [small,self_mem_nhdsWithin] with s h n
    rw [div_le_iff₀ (sq_pos_of_ne_zero n)];linear_combination (norm:=ring_nf) (gamma_bounds h).2 <;>norm_num
abbrev V:=Fin 3→ℝ
def dot(n m:V):ℝ:=∑i,n i*m i
def H(n:V)(i j:Fin 3):ℝ:=12*n i*n j-(if i=j then 3 else 0)
theorem Hessian(n v:V): HasDerivAt (deriv (ShockHessian.h (dot v v) (dot n v)))
    (∑i,∑j,H n i j*v i*v j) 0:=by
  convert ShockHessian.hsecond (dot v v) (dot n v) using 1
  simp [H,dot,Fin.sum_univ_three];ring
def contraction(n m:V):ℝ:=∑i,∑j,H n i j*H m i j
theorem contraction_id(n m:V)(N:dot n n=1)(M:dot m m=1):
    contraction n m=144*(dot n m)^2-45:=by
  simp [contraction,H,dot,Fin.sum_univ_three]
  unfold dot at N M;rw [Fin.sum_univ_three] at N M
  linear_combination (norm:=ring_nf) -36*N-36*M
theorem angle_mean:(∫c in (-1:ℝ)..1,(144*c^2-45))/2=3:=by
  rw [intervalIntegral.integral_sub ((by fun_prop:Continuous (fun c:ℝ↦144*c^2)).intervalIntegrable _ _) (intervalIntegrable_const (c:=(45:ℝ))),intervalIntegral.integral_const_mul,integral_pow,intervalIntegral.integral_const]
  norm_num
theorem physical_coefficient(n m:V)(N:dot n n=1)(M:dot m m=1):
    (π^2/24)*(contraction n m-3)=6*π^2*((dot n m)^2-1/3):=by
  rw [contraction_id n m N M];ring
#print axioms gamma_jet
#print axioms Hessian
#print axioms physical_coefficient
end AdS5CFT4.SUSY.ColliderString
