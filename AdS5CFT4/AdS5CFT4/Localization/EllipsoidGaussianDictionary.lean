import AdS5CFT4.Localization.EllipsoidWeylDominance
import AdS5CFT4.Localization.EllipsoidCartanUpsilon
import AdS5CFT4.Localization.Center
/-! # Actual finite Upsilon matrix model to Gaussian at tuned imaginary mass
The complete perturbative SU(N) localized integrand has N−1
Cartan Upsilon-derivative factors and genuine root pairs.
Use a common cutoff edge normalization computed previously,
then prove the original complex determinant equals the real
positive product that is uniformly dominated by the Weyl
Gaussian. The actual normalized centered Wilson term converges
for each finite N, including either ellipsoid circle through
t=b√λ/(2√N) or t=b⁻¹√λ/(2√N). Localization saddle formula,
the supersymmetric insertion, and the cancellation of any
instanton part at this tuned mass are separate physical inputs;
here the entire perturbative determinant and integral are proved.
-/
open Real Filter Set Finset MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidGaussianDictionary
open EllipsoidRenormalizedModes EllipsoidFiniteUpsilon EllipsoidCartanUpsilon
open EllipsoidWeylDominance MassLinear

def fullDet {N:ℕ}(b:ℝ)(n:ℕ)(x:cartan N):ℂ:=
  ((edge b (n+1) (n+1):ℂ)*deriv (upsilon b (n+1) (n+1)) 0/
    upsilon b (n+1) (n+1) (b:ℂ))^(N-1)*
  ∏i:Fin N,∏j∈Ioi i,(edge b (n+1) (n+1):ℂ)^2*originalPair b (x j-x i) (n+1) (n+1)

theorem actual_det {N:ℕ}{b:ℝ}(B:0<b)(n:ℕ)(x:cartan N):
    fullDet b n x=(weight b n x:ℂ):=by
  unfold fullDet
  rw [mul_div_assoc,actual_cartan B (Nat.succ_pos _) (Nat.succ_pos _),←Complex.ofReal_mul,
    cartan_normalized B (Nat.succ_pos _) (Nat.succ_pos _)]
  simp only [Complex.ofReal_one,one_pow,one_mul]
  simp_rw [actual_pair]
  unfold weight renPair
  push_cast
  rfl

def centeredSource {N:ℕ}(j:Fin N)(t:ℝ):cartan N:=fun i ↦singleSource j t i-t/N

theorem centered_lin {N:ℕ}(j:Fin N)(t:ℝ)(x:cartan N):
    lin (centeredSource j t) x=t*traceFree x j:=by
  unfold lin centeredSource traceFree
  simp_rw [sub_mul,sum_sub_distrib,←mul_sum]
  have H:(∑i,singleSource j t i*x i)=t*x j:=by simp [singleSource,ite_mul]
  rw [H]
  ring

def cutPartition(N:ℕ)(b:ℝ)(n:ℕ):ℝ:=sourceCutoff b n (0:cartan N)
def cutWilson(N:ℕ)(b:ℝ)(n:ℕ)(t:ℝ):ℝ:=
  (∑j:Fin N,sourceCutoff b n (centeredSource j t))/((N:ℝ)*cutPartition N b n)

theorem partition_limit (N:ℕ){b:ℝ}(B:0<b):
    Tendsto (cutPartition N b) atTop (𝓝 (partition N)):=integral_limit B (0:cartan N)

theorem centered_integral {N:ℕ}(j:Fin N)(t:ℝ):
    sourceIntegral (centeredSource j t)=∫x:cartan N,weylWeight x*exp (t*traceFree x j) ∂gaussianCartan N:=by
  unfold sourceIntegral sourceWeight
  simp only [←exp_sum]
  change (∫x:cartan N,weylWeight x*exp (lin (centeredSource j t) x) ∂gaussianCartan N)=_
  simp_rw [centered_lin]

theorem wilson_limit {N:ℕ}(N0:0<N){b:ℝ}(B:0<b)(t:ℝ):
    Tendsto (fun n:ℕ ↦cutWilson N b n t) atTop (𝓝 (wilsonSU N t)):=by
  have H:Tendsto (fun n:ℕ ↦∑j:Fin N,sourceCutoff b n (centeredSource j t)) atTop
      (𝓝 (∑j:Fin N,sourceIntegral (centeredSource j t))):=
    tendsto_finsetSum _ (fun j _ ↦integral_limit B (centeredSource j t))
  have D:= (partition_limit N B).const_mul (N:ℝ)
  have P:0<(N:ℝ)*partition N:=mul_pos (by positivity) (partition_pos N)
  have T:=H.div D P.ne'
  simp_rw [centered_integral] at T
  exact T

def firstCircle(N:ℕ)(b lam:ℝ)(n:ℕ):ℝ:=cutWilson N b n (b*sqrt lam/(2*sqrt N))
def secondCircle(N:ℕ)(b lam:ℝ)(n:ℕ):ℝ:=cutWilson N b n (sqrt lam/(2*b*sqrt N))
theorem circle_limits {N:ℕ}(N0:0<N){b:ℝ}(B:0<b)(lam:ℝ):
    Tendsto (firstCircle N b lam) atTop (𝓝 (wilsonSU N (b*sqrt lam/(2*sqrt N)))) ∧
    Tendsto (secondCircle N b lam) atTop (𝓝 (wilsonSU N (sqrt lam/(2*b*sqrt N)))):=
  ⟨wilson_limit N0 B _,wilson_limit N0 B _⟩

#print axioms actual_det
#print axioms circle_limits
end AdS5CFT4.Localization.EllipsoidGaussianDictionary
