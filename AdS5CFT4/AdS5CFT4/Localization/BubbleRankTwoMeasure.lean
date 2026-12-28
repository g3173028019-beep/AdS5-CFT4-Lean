import AdS5CFT4.Localization.BubbleRankTwoADHM
import AdS5CFT4.Localization.BubbleRankTwoOrbit
import AdS5CFT4.Localization.MagneticPositivity
/-! # Exact measured S-transform of the resolved fused double fundamental
For each ordered pair, use the original theta-tilted magnetic integrand
with conjugate imaginary shifted roots, not an electric character put
in by hand. The measured one-sector identity is reused for the same
tracefree real coweight. Since the verified two-label fibre cardinality
is 2 on distinct colours and 1 on doubled colours, the resolved
fixed-point weighting is precisely the ordered sum over these sectors.
The physical interpretation of the fused operator uses the localization
prescription above; this is not the isolated symmetric line. -/
noncomputable section
open Finset MeasureTheory Real UpperHalfPlane
open scoped BigOperators UpperHalfPlane MatrixGroups
namespace AdS5CFT4.Localization.BubbleRankTwo
open MinusculeMagnet MagneticUnshifted MagneticMehta

def centeredCharge{N:ℕ}(i j:Fin N):cartan N:=
    fun k↦(charge i j k:ℝ)-2/N

theorem charge_real{N:ℕ}(i j k:Fin N):
    (charge i j k:ℝ)=(if k=i then 1 else 0)+(if k=j then 1 else 0):=by
  unfold charge
  push_cast
  split <;>split <;>simp_all

theorem source_pair_exponent{N:ℕ}(i j:Fin N)(t:ℝ)(x:cartan N):
    ∑k:Fin N,t*centeredCharge i j k*x k=t*traceFree x i+t*traceFree x j:=by
  have E(a:Fin N):(∑k:Fin N,(if k=a then (1:ℝ) else 0)*x k)=x a:=by simp [ite_mul]
  have F(k:Fin N):t*centeredCharge i j k*x k=t*((if k=i then (1:ℝ) else 0)*x k)+t*((if k=j then (1:ℝ) else 0)*x k)-(2*t/N)*x k:=by
    unfold centeredCharge
    rw [charge_real]
    ring
  simp_rw [F,sum_sub_distrib,sum_add_distrib]
  rw [←mul_sum,←mul_sum,←mul_sum,E,E]
  unfold traceFree
  ring

def pairElectric{N:ℕ}(i j:Fin N)(t:ℝ):ℝ:=
    ∫x:cartan N,weylWeight x*Real.exp (t*traceFree x i)*Real.exp (t*traceFree x j) ∂gaussianCartan N

theorem pair_source{N:ℕ}(i j:Fin N)(t:ℝ):
    sourceIntegral (fun k↦t*centeredCharge i j k)=pairElectric i j t:=by
  unfold sourceIntegral pairElectric
  apply integral_congr_ae
  filter_upwards with x
  unfold sourceWeight
  rw [←Real.exp_sum,source_pair_exponent,Real.exp_add,mul_assoc]

theorem magnetic_pair{N:ℕ}(i j:Fin N)(z:ℂ):
    raw (centeredCharge i j) z=pairElectric i j ‖z‖:=by
  rw [complete,measured,pair_source]

theorem pair_integrable{N:ℕ}(i j:Fin N)(t:ℝ):
    Integrable (fun x:cartan N↦weylWeight x*Real.exp (t*traceFree x i)*Real.exp (t*traceFree x j)) (gaussianCartan N):=by
  apply (integrable_sourceWeight (fun k↦t*centeredCharge i j k)).congr
  filter_upwards with x
  unfold sourceWeight
  rw [←Real.exp_sum,source_pair_exponent,Real.exp_add,mul_assoc]

theorem actual_positive{N:ℕ}(i j:Fin N)(z:ℂ):
    0<raw (centeredCharge i j) z ∧ Integrable (rho (centeredCharge i j) z) (gaussianCartan N):=
  MagneticPositivity.actual_integrable _ _

def fusedOriginal(N:ℕ)(τ:ℍ):ℝ:=
    (∑i:Fin N,∑j:Fin N,raw (centeredCharge i j) (z τ))/partition N

def electricTensor(N:ℕ)(t:ℝ):ℝ:=
    (∫x:cartan N,weylWeight x*(∑i:Fin N,Real.exp (t*traceFree x i))^2 ∂gaussianCartan N)/partition N

theorem pair_sum_measured(N:ℕ)(t:ℝ):
    (∑i:Fin N,∑j:Fin N,pairElectric i j t)=
      ∫x:cartan N,weylWeight x*(∑i:Fin N,Real.exp (t*traceFree x i))^2 ∂gaussianCartan N:=by
  unfold pairElectric
  have F(i:Fin N):(∑j:Fin N,∫x:cartan N,weylWeight x*Real.exp (t*traceFree x i)*Real.exp (t*traceFree x j) ∂gaussianCartan N)=
      ∫x:cartan N,∑j:Fin N,weylWeight x*Real.exp (t*traceFree x i)*Real.exp (t*traceFree x j) ∂gaussianCartan N:=
    (integral_finsetSum (univ:Finset (Fin N)) (fun j _↦pair_integrable i j t)).symm
  simp_rw [F]
  rw [←integral_finsetSum (univ:Finset (Fin N)) (fun i _↦integrable_finsetSum (univ:Finset (Fin N)) (fun j _↦pair_integrable i j t))]
  apply integral_congr_ae
  filter_upwards with x
  rw [pow_two,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem measured_fused(N:ℕ)(τ:ℍ):
    fusedOriginal N τ=electricTensor N (sqrt (π/(ModularGroup.S • τ).im)):=by
  have E:sqrt (π/(ModularGroup.S • τ).im)=‖z τ‖:=by
    rw [DyonicCircle.S_parameter,←phase_norm,sqrt_sq (norm_nonneg _)]
  unfold fusedOriginal electricTensor
  simp_rw [magnetic_pair]
  rw [pair_sum_measured,E]

/-- A normalized trace tensor of dimension N², not a product of two
already averaged fundamental loops. -/
def fusedNormalized(N:ℕ)(τ:ℍ):ℝ:=fusedOriginal N τ/(N:ℝ)^2

theorem measured_normalized(N:ℕ)(τ:ℍ):
    fusedNormalized N τ=electricTensor N (sqrt (π/(ModularGroup.S • τ).im))/(N:ℝ)^2:=by
  rw [fusedNormalized,measured_fused]

#print axioms magnetic_pair
#print axioms measured_fused
end AdS5CFT4.Localization.BubbleRankTwo
