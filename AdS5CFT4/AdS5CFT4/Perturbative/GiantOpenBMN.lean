import AdS5CFT4.Perturbative.GiantOpenSpectrum
import AdS5CFT4.Perturbative.GiantOpenWorldsheet
import AdS5CFT4.Perturbative.GiantOpenGeometry
/-! # Independent open BMN one-oscillator slope

L is the actual marked word length, J=L−1 its number of Y vacuum
letters. The projected Z impurity spectrum has m=1,...,J−1. The coefficient
λ/(8π²) of the genuine one-loop Hamiltonian is the weak-side input.
In the strong-side free pp-wave string the integrated p⁺ over [0,π]
fixes κ=2α′p⁺ (not α′p⁺); hence g_open=λ′/4 in the BMN limit.
No all-order weak/strong identification, finite-J corrections to the
full quantum string, or interacting open/closed mixing is asserted.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantOpen
open Filter Real PPWave
open scoped Topology

def halfAngle (n m : ℕ) : ℝ := π*m/(2*(n+2))
def gaugeCoefficient (n m : ℕ) : ℝ := ((n:ℝ)+2)^2/(8*π^2)*(4*sin (halfAngle n m)^2)

theorem physical_gauge_coefficient (n : ℕ) (m : Sites n) :
    gaugeCoefficient n (m.val+1)=((n:ℝ)+2)^2/(8*π^2)*energy n m := by
  unfold gaugeCoefficient energy halfAngle angle
  push_cast
  rw [show π*(m.val+1)/(n+2)=2*(π*(m.val+1)/(2*(n+2))) by
    have hJ : (n:ℝ)+2≠0 := by positivity
    field_simp [hJ],
    Real.cos_two_mul_eq_one_sub]
  ring

theorem gauge_factorized (n m : ℕ) :
    gaugeCoefficient n m=(m:ℝ)^2/8*sinc (halfAngle n m)^2 := by
  have hs (x : ℝ) : x*sinc x=sin x := by
    by_cases hx : x=0
    · simp [hx]
    · rw [Real.sinc_of_ne_zero hx];field_simp
  rw [gaugeCoefficient,←hs]
  unfold halfAngle
  have hJ : (n:ℝ)+2≠0 := by positivity
  field_simp [Real.pi_ne_zero,hJ]
  ring

theorem actual_gauge_limit (m : ℕ) :
    Tendsto (fun n=>gaugeCoefficient n m) atTop (𝓝 ((m:ℝ)^2/8)) := by
  have t : Tendsto (fun n : ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0) := by
    have A := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    norm_num [Function.comp_def,Nat.cast_add,add_assoc] at A ⊢
    exact A
  have u : Tendsto (fun n=>halfAngle n m) atTop (𝓝 0) := by
    convert t.const_mul (π*m/2) using 1
    · funext n
      unfold halfAngle
      have hJ : (n:ℝ)+2≠0 := by positivity
      field_simp [hJ]
    · ring
  have v : Tendsto (fun n=>sinc (halfAngle n m)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sinc.tendsto 0).comp u
  simp_rw [gauge_factorized]
  simpa using (v.pow 2).const_mul ((m:ℝ)^2/8)

def stringFrequency (m : ℕ) (g : ℝ) : ℝ := sqrt (1+g/4*(m:ℝ)^2)

theorem positive_string_branch (m : ℕ) (hm : 0<m) (g ω : ℝ)
    (hg : 0≤g) (hω : 0≤ω) :
    (∀ t σ,waveResidual (g/4) (dirichletMode m ω) t σ=0) ↔ ω=stringFrequency m g := by
  have H : 0≤1+g/4*(m:ℝ)^2 := by positivity
  rw [open_mode_frequency _ _ hm]
  constructor
  · intro h
    unfold stringFrequency
    nlinarith [sq_sqrt H,sqrt_nonneg (1+g/4*(m:ℝ)^2)]
  · rintro rfl
    exact sq_sqrt H

theorem string_linear (m : ℕ) : HasDerivAt (stringFrequency m) ((m:ℝ)^2/8) 0 := by
  have a : HasDerivAt (fun g : ℝ=>1+g/4*(m:ℝ)^2) ((m:ℝ)^2/4) 0 := by
    convert (((hasDerivAt_id (0:ℝ)).div_const 4).mul_const ((m:ℝ)^2)).const_add 1 using 1 <;> norm_num <;> ring
  have b:=a.sqrt (by simp)
  unfold stringFrequency
  convert b using 1 <;> norm_num <;> ring

/-- Derive the strong-side BMN gradient from the previous flux
quantization theorem and actual integrated open-string momentum.
E denotes the excitation's Δ−J above the heavy brane background,
not the total determinant charge. -/
theorem open_flux_gradient_limit {gs α r : ℝ} {g E₀ : ℝ}
    {N : ℕ→ℕ} {L E : ℕ→ℝ}
    (hg : 0<gs) (hα : 0<α) (hr : 0<r) (hL : ∀ n,0<L n)
    (hsum : ∀ n : ℕ,2*((n:ℝ)+2)+E n≠0)
    (hflux : ∀ n,AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L n^4) r=(2*π)^4*α^2*N n)
    (hE : Tendsto E atTop (𝓝 E₀))
    (hlam : Tendsto (fun n=>(4*π*gs*N n)/((n:ℝ)+2)^2) atTop (𝓝 g)) :
    Tendsto (fun n=>stringGradient α (L n) ((n:ℝ)+2+E n) ((n:ℝ)+2)/4)
       atTop (𝓝 (g/4)) := by
  have invJ : Tendsto (fun n : ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0) := by
    have A := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    norm_num [Function.comp_def,Nat.cast_add,add_assoc] at A ⊢
    exact A
  have e : Tendsto (fun n=>E n/(2*((n:ℝ)+2))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using ((hE.mul invJ).div_const 2)
  have one : Tendsto (fun n=>(1+E n/(2*((n:ℝ)+2)))^2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add e).pow 2
  simp_rw [fun n : ℕ=>finite_string_gradient hg hα (hL n) hr
     (show 0<(n:ℝ)+2 by positivity) (hsum n) (hflux n)]
  simpa using (hlam.div one (by norm_num)).div_const 4

/-- On each actual available mode m≥1, the gauge coefficient converges
to the independently normalized open pp-wave oscillator's coupling
derivative. The eventually-available condition J>m is explicit. -/
theorem actual_open_bmn_match (m : ℕ) (hm : 0<m) :
    (∀ᶠ n : ℕ in atTop, ∃ k : Sites n, k.val+1=m ∧
      gaugeCoefficient n m=((n:ℝ)+2)^2/(8*π^2)*energy n k) ∧
    Tendsto (fun n=>gaugeCoefficient n m) atTop (𝓝 (deriv (stringFrequency m) 0)) := by
  constructor
  · filter_upwards [eventually_ge_atTop m] with n hn
    let k : Sites n := ⟨m-1,by omega⟩
    have h : k.val+1=m := by change m-1+1=m;omega
    exact ⟨k,h,by rw [←h,physical_gauge_coefficient]⟩
  · rw [(string_linear m).deriv]
    exact actual_gauge_limit m

#print axioms physical_gauge_coefficient
#print axioms open_flux_gradient_limit
#print axioms positive_string_branch
#print axioms actual_open_bmn_match
end AdS5CFT4.Perturbative.GiantOpen
