import AdS5CFT4.Localization.Planar
import AdS5CFT4.Localization.Center
import Mathlib.Data.Nat.Choose.Cast

/-! # Finite-rank protected coupling response of the circular line

Correa–Henn–Maldacena–Sever identify λ∂λ log〈W〉/(2π²) with the
Bremsstrahlung function / near-BPS cusp coefficient (arXiv:1202.4455).
That defect Ward identity is external physics input. Below the response is
evaluated and differentiated on the already-measured circle observable,
including the U(1) subtraction at finite N. -/
open Finset Real Filter Set
open scoped BigOperators Topology
noncomputable section
namespace AdS5CFT4.Localization

def circleU (N : ℕ) (lam : ℝ) : ℝ := wilson N (√(lam/(4*N)))
def circleSU (N : ℕ) (lam : ℝ) : ℝ := wilsonSU N (√(lam/(4*N)))

/-- Observable of the circle as a function of z=t², analytically continued
by its proved finite polynomial. Used only where λ≥0 to identify with the integral. -/
def sourceLoop (N : ℕ) (z : ℝ) : ℝ := exp (z/2) * associatedAtNeg N z / N
def assocSlope (N : ℕ) (z : ℝ) : ℝ := ∑ k ∈ range N,
  (N.choose (k+1):ℝ) * ((k:ℝ)*z^(k-1)) / k.factorial

theorem assoc_hasDerivAt (N : ℕ) (z : ℝ) :
    HasDerivAt (associatedAtNeg N) (assocSlope N z) z := by
  apply HasDerivAt.fun_sum
  intro k _
  simpa only [mul_one, Pi.pow_apply] using ((((hasDerivAt_id' z).pow k).const_mul
    (N.choose (k+1):ℝ)).div_const (k.factorial : ℝ))

theorem assoc_positive {N : ℕ} (hN : 0<N) {z : ℝ} (hz : 0≤z) :
    0 < associatedAtNeg N z := by
  apply Finset.sum_pos' (fun k _ ↦ by positivity)
  refine ⟨0,Finset.mem_range.mpr hN,?_⟩
  simp; exact_mod_cast hN

theorem assocSlope_nonneg (N : ℕ) {z : ℝ} (hz : 0≤z) : 0 ≤ assocSlope N z :=
  sum_nonneg (fun k _ ↦ by positivity)

theorem circleU_eq {N : ℕ} (lam : ℝ) (hl : 0≤lam) :
    circleU N lam = sourceLoop N (lam/(4*N)) := by
  rw [circleU,wilson_associated,Real.sq_sqrt (by positivity)];rfl

theorem circleSU_eq {N : ℕ} (hN : 0<N) (lam : ℝ) (hl : 0≤lam) :
    circleSU N lam = exp (-(lam/(4*N))/(2*N)) * sourceLoop N (lam/(4*N)) := by
  rw [circleSU,wilsonSU_factor N hN,Real.sq_sqrt (by positivity)]
  rw [← circleU_eq lam hl]; rfl

theorem sourceLoop_positive {N : ℕ} (hN : 0<N) {z : ℝ} (hz : 0≤z) : 0 < sourceLoop N z := by
  unfold sourceLoop
  exact div_pos (mul_pos (exp_pos _) (assoc_positive hN hz)) (by exact_mod_cast hN)

private theorem sourceLoopDeriv (N : ℕ) (z : ℝ) :
    HasDerivAt (sourceLoop N)
      ((exp (z/2)*(1/2)*associatedAtNeg N z + exp (z/2)*assocSlope N z)/N) z := by
  have h := (((hasDerivAt_id' z).div_const 2).exp.mul (assoc_hasDerivAt N z)).div_const (N:ℝ)
  convert h using 1
  rfl

theorem sourceLogSlope {N : ℕ} (hN : 0<N) {z : ℝ} (hz : 0≤z) :
    HasDerivAt (fun a ↦ log (sourceLoop N a)) (1/2 + assocSlope N z/associatedAtNeg N z) z := by
  have ha := (assoc_positive hN hz).ne'
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  convert (sourceLoopDeriv N z).log (sourceLoop_positive hN hz).ne' using 1
  unfold sourceLoop
  field_simp

theorem sourceSULogSlope {N : ℕ} (hN : 0<N) {z : ℝ} (hz : 0<z) :
    HasDerivAt (fun a ↦ log (exp (-a/(2*N))*sourceLoop N a))
      ((1/2 + assocSlope N z/associatedAtNeg N z) - 1/(2*N)) z := by
  have hE : HasDerivAt (fun a : ℝ ↦ -a/(2*N)) (-1/(2*N)) z :=
    (hasDerivAt_id' z).neg.div_const _
  have h := hE.add (sourceLogSlope hN hz.le)
  have H : (fun a : ℝ ↦ log (exp (-a/(2*N))*sourceLoop N a)) =ᶠ[𝓝 z]
      (fun a ↦ -a/(2*N) + log (sourceLoop N a)) := by
    filter_upwards [lt_mem_nhds hz] with a ha
    rw [Real.log_mul (exp_ne_zero _) (sourceLoop_positive hN ha.le).ne',Real.log_exp]
  convert h.congr_of_eventuallyEq H using 1
  ring

/-- Direct coupling derivative. Interpreting this as the cusp or radiated power
is the named defect Ward input, not part of this definition. -/
def circleResponse (w : ℝ → ℝ) (lam : ℝ) : ℝ :=
  lam/(2*π^2)*deriv (fun l ↦ log (w l)) lam

theorem responseU_exact {N : ℕ} (hN : 0<N) {lam : ℝ} (hl : 0<lam) :
    circleResponse (circleU N) lam =
      lam/(8*π^2*N) * (1/2+assocSlope N (lam/(4*N))/associatedAtNeg N (lam/(4*N))) := by
  have harg : 0 ≤ lam/(4*(N:ℝ)) := div_nonneg hl.le (by positivity)
  have hs := (sourceLogSlope hN harg).comp lam
    ((hasDerivAt_id' lam).div_const (4*N:ℝ))
  have eq : (fun l ↦ log (circleU N l)) =ᶠ[𝓝 lam]
      ((fun z ↦ log (sourceLoop N z)) ∘ fun l : ℝ ↦ l/(4*N)) := by
    filter_upwards [lt_mem_nhds hl] with l h; rw [circleU_eq l h.le];rfl
  rw [circleResponse, eq.deriv_eq, hs.deriv]
  ring

theorem responseSU_subtract {N : ℕ} (hN : 0<N) {lam : ℝ} (hl : 0<lam) :
    circleResponse (circleSU N) lam = circleResponse (circleU N) lam - lam/(16*π^2*N^2) := by
  rw [responseU_exact hN hl]
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have harg : 0 < lam/(4*(N:ℝ)) := div_pos hl (by positivity)
  have hs := (sourceSULogSlope hN harg).comp lam
    ((hasDerivAt_id' lam).div_const (4*N:ℝ))
  have eq : (fun l ↦ log (circleSU N l)) =ᶠ[𝓝 lam]
      ((fun z ↦ log (exp (-z/(2*N))*sourceLoop N z)) ∘ fun l : ℝ ↦ l/(4*N)) := by
    filter_upwards [lt_mem_nhds hl] with l h; rw [circleSU_eq hN l h.le];rfl
  rw [circleResponse,eq.deriv_eq,hs.deriv]
  ring

theorem assoc_at_zero {N : ℕ} (hN : 0<N) : associatedAtNeg N 0 = N := by
  unfold associatedAtNeg
  rw [sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · simp [hN]

theorem assocSlope_at_zero (N : ℕ) : assocSlope N 0 = N.choose 2 := by
  unfold assocSlope; rw [sum_eq_single 1]
  · simp
  · intro k _ hk
    by_cases h : k=0
    · simp [h]
    · simp [zero_pow (by omega : k-1≠0)]
  · intro h
    have hN : N<2 := by simp only [Finset.mem_range,not_lt] at h; omega
    simp [Nat.choose_eq_zero_of_lt hN]

theorem weak_responseU {N : ℕ} (hN : 0<N) :
    Tendsto (fun lam ↦ circleResponse (circleU N) lam/lam) (𝓝[>] (0:ℝ))
      (𝓝 (1/(16*π^2))) := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hcont : ContinuousAt (fun l : ℝ ↦ (1/(8*π^2*N))*
      (1/2+assocSlope N (l/(4*N))/associatedAtNeg N (l/(4*N)))) 0 := by
    have hs : Continuous (assocSlope N) := by unfold assocSlope; fun_prop
    have ha : Continuous (associatedAtNeg N) := by unfold associatedAtNeg; fun_prop
    have hn0 : associatedAtNeg N ((0:ℝ)/(4*N)) ≠ 0 := by simpa only [zero_div,assoc_at_zero hN] using hn
    exact continuousAt_const.mul (continuousAt_const.add (((hs.comp (by fun_prop : Continuous (fun l : ℝ ↦ l/(4*N)))).continuousAt).div
      (ha.comp (by fun_prop : Continuous (fun l : ℝ ↦ l/(4*N)))).continuousAt hn0))
  have hval : 1/(8*π^2*N) * (1/2+assocSlope N 0/associatedAtNeg N 0) = 1/(16*π^2) := by
    rw [assoc_at_zero hN,assocSlope_at_zero,Nat.cast_choose_two]
    field_simp (disch := positivity)
    <;> ring
  have hc := hcont.continuousWithinAt (s := Ioi 0)
  change Tendsto _ _ _ at hc
  simp only [zero_div, hval] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl' : 0<l := hl
  rw [responseU_exact hN hl']
  field_simp

theorem weak_responseSU {N : ℕ} (hN : 0<N) :
    Tendsto (fun lam ↦ circleResponse (circleSU N) lam/lam) (𝓝[>] (0:ℝ))
      (𝓝 ((1-1/(N:ℝ)^2)/(16*π^2))) := by
  have h := (weak_responseU hN).sub_const (1/(16*π^2*N^2))
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have he : 1/(16*π^2) - 1/(16*π^2*N^2)=(1-1/(N:ℝ)^2)/(16*π^2) := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl' : 0<l := hl
  rw [responseSU_subtract hN hl']
  field_simp

#print axioms responseSU_subtract
#print axioms weak_responseU
end AdS5CFT4.Localization
