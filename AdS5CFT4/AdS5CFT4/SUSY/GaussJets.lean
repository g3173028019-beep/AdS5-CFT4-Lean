import AdS5CFT4.SUSY.ConformalJets
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-! # Exact analytic jets for scalar power series in their convergence disk
We evaluate Mathlib's Fréchet derivative series on 1, preserving its
convergence radius. The Euler derivatives below use truthful convergent
series, retaining zero and linear terms rather than dividing by x. -/
noncomputable section
namespace AdS5CFT4.SUSY.Blocks
open FormalMultilinearSeries Filter
open scoped Topology ENNReal
abbrev ScalarSeries := FormalMultilinearSeries ℂ ℂ ℂ

def slope (p : ScalarSeries) : ScalarSeries :=
  (ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).compFormalMultilinearSeries p.derivSeries

theorem slope_coeff (p : ScalarSeries) (n : ℕ) :
    (slope p).coeff n=((n:ℂ)+1)*p.coeff (n+1) := by
  change p.derivSeries.coeff n 1=_
  rw [derivSeries_coeff_one,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem slope_radius (p : ScalarSeries) : p.radius≤(slope p).radius :=
  p.radius_le_radius_derivSeries.trans (p.derivSeries.radius_le_radius_continuousLinearMap_comp _)

theorem powers (p : ScalarSeries) {x : ℂ} (hx : ‖x‖ₑ<p.radius) :
    HasSum (fun n => x^n*p.coeff n) (p.sum x) := by
  simpa only [apply_eq_pow_smul_coeff,smul_eq_mul] using p.hasSum (x:=x) (by simpa using hx)

theorem slope_deriv (p : ScalarSeries) {x : ℂ} (hx : ‖x‖ₑ<p.radius) :
    HasDerivAt p.sum ((slope p).sum x) x := by
  apply (p.hasDerivAt_sum hx).congr_deriv
  rw [← (powers (slope p) (hx.trans_le (slope_radius p))).tsum_eq]
  apply tsum_congr; intro n
  simp only [slope_coeff,smul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem disk_jet (p : ScalarSeries) {x : ℂ} (hx : ‖x‖ₑ<p.radius) :
    Jet p.sum x ((slope p).sum x) ((slope (slope p)).sum x) := by
  have H : ∀ᶠ z in 𝓝 x, ‖z‖ₑ<p.radius := (isOpen_lt continuous_enorm continuous_const).mem_nhds hx
  exact ⟨slope_deriv p hx,(slope_deriv (slope p) (hx.trans_le (slope_radius p))).congr_of_eventuallyEq
    (H.mono fun _ hz ↦ (slope_deriv p hz).deriv),H.mono fun _ hz ↦ (slope_deriv p hz).differentiableAt⟩

theorem euler_sum (p : ScalarSeries) {x : ℂ} (hx : ‖x‖ₑ<p.radius) :
    HasSum (fun n : ℕ ↦ x^n*((n:ℂ)*p.coeff n)) (x*(slope p).sum x) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,pow_zero,CharP.cast_eq_zero,zero_mul,mul_zero,sub_zero]
  have q:=(powers (slope p) (hx.trans_le (slope_radius p))).mul_left x
  apply q.congr
  intro n; simp [slope_coeff,pow_succ]; ring

theorem euler2_sum (p : ScalarSeries) {x : ℂ} (hx : ‖x‖ₑ<p.radius) :
    HasSum (fun n : ℕ ↦ x^n*((n:ℂ)*((n:ℂ)-1)*p.coeff n))
      (x^2*(slope (slope p)).sum x) := by
  apply (hasSum_nat_add_iff' 2).mp
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,Nat.cast_one,
    sub_self,zero_mul,mul_zero,add_zero,sub_zero]
  have q:=(powers (slope (slope p)) ((hx.trans_le (slope_radius p)).trans_le (slope_radius _))).mul_left (x^2)
  apply q.congr
  intro n; simp [slope_coeff,pow_succ]; ring

#print axioms disk_jet
#print axioms euler2_sum
end AdS5CFT4.SUSY.Blocks
