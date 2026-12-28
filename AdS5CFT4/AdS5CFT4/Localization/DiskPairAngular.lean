import AdS5CFT4.Localization.DiskPairFarLimit
import AdS5CFT4.Protected.BFGreenAngle
/-! # Independent angular Newton-kernel integral for a circular-disk pair
Reuse the already derived beta-integral angular evaluation. To avoid
rebuilding a large unrelated Witten-diagram closure after the cloud
recovery, the actual polar Newton kernel is written directly on the
disk coordinates, with exactly the same angular measure, coefficient
(zr)²/(4π³), and gap E−2zr cosθ as Protected.BFExchangeBulkGreen.
The full typed protected-to-localization equality is recorded in the
separate DiskPairGreenBridge target. The present actual integral is
not defined as its rational evaluation.
-/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DiskPairAngular
open DiskPairKernel DiskPairFarLimit
open AdS5CFT4.Protected.Witten.BFExchange (angular_scaled)
theorem scale_sqrt {a b:ℝ}(A:0<a)(B:0<b):
    π/b^2*((a/b)^(-(3/2:ℝ))+(a/b)^(-(1/2:ℝ)))=π*(a+b)/(a*b*sqrt (a*b)):=by
  have P:0<a/b:=div_pos A B
  rw [show -(3/2:ℝ)= -(1/2:ℝ)-1 by norm_num,rpow_sub_one P.ne',rpow_neg P.le,
    ←sqrt_eq_rpow,sqrt_div A.le,sqrt_mul A.le]
  field_simp [A.ne',B.ne',(sqrt_pos.2 A).ne',(sqrt_pos.2 B).ne'] <;> nlinarith [sq_sqrt B.le]
theorem angular_explicit {A B:ℝ}(P:0<A-B)(Q:0<A+B):
    (∫θ in Ioo (-π) π,((A-B*cos θ)^2)⁻¹)=2*π*A/((A^2-B^2)*sqrt (A^2-B^2)):=by
  rw [angular_scaled P Q,scale_sqrt P Q,show (A-B)*(A+B)=A^2-B^2 by ring,
    show A-B+(A+B)=2*A by ring]
  ring
def angularGreen(R T z r φ ψ d:ℝ):ℝ:=
  (z*r)^2/(4*π^3)*(∫θ in Ioo (-π) π,((rawE R T z r φ ψ d-2*z*r*cos θ)^2)⁻¹)
theorem original_green {R T z r φ ψ d:ℝ}(D:0<d):
    angularGreen R T z r φ ψ d=rawGreen R T z r φ ψ d:=by
  have H:0≤planeSq R T z r φ ψ:=by unfold planeSq;positivity
  have P:0<rawE R T z r φ ψ d-2*z*r:=by
    unfold rawE F
    nlinarith [sq_pos_of_pos D,sq_nonneg (z-r)]
  have Q:0<rawE R T z r φ ψ d+2*z*r:=by
    unfold rawE F
    nlinarith [sq_pos_of_pos D,sq_nonneg (z+r)]
  have K:0<(rawE R T z r φ ψ d)^2-(2*z*r)^2:=by
    nlinarith only [mul_pos P Q]
  unfold angularGreen
  rw [angular_explicit P Q]
  unfold rawGreen rawD
  field_simp [pi_ne_zero,K.ne',(sqrt_pos.2 K).ne'] <;> ring
def angularDensity(R T d:ℝ)(p:Pair):ℝ:=
  (R/p.1.1^2)*(T/p.2.1^2)*angularGreen R T p.1.1 p.2.1 p.1.2 p.2.2 d
theorem angular_exchange {R T d:ℝ}(D:0<d):
    (∫p,angularDensity R T d p ∂pair R T)=exchange R T d:=by
  unfold exchange
  apply integral_congr_ae
  filter_upwards with p
  unfold angularDensity areaWeighted
  rw [original_green D]
theorem actual_angular_far {R T:ℝ}(R0:0<R)(T0:0<T):
    Tendsto (fun e ↦(∫p,angularDensity R T (1/e) p ∂pair R T)/e^4)
      (𝓝[>] (0:ℝ)) (𝓝 (2*R^2*T^2)):=by
  apply (far_exchange R0 T0).congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  rw [angular_exchange (one_div_pos.2 E.out)]
#print axioms original_green
#print axioms angular_exchange
#print axioms actual_angular_far
end AdS5CFT4.Localization.DiskPairAngular
