import AdS5CFT4.Perturbative.D3BMNLimit

/-! # Why the worldsheet gradient coefficient tends to λ/J²

Derive p⁺ from the actual coordinate covector, and κ=α′p⁺ from the
canonical derivative of the tension-normalized Polyakov pullback integrated
over the closed string. The finite-J replacement Δ+J→2J is *not* made
identically. The final identification uses independent D3 five-form charge
quantization and gYM²=4πg_s normalization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPWave
open AdS5CFT4.Moduli Filter MeasureTheory
open scoped Topology Interval
set_option linter.unusedSimpArgs false

def lightP (L Δ J : ℝ) := (Δ+J)/(2*L^2)

theorem null_charge_pullback {L : ℝ} (hL : L≠0) (Δ J : ℝ) (v : Penrose.Vel) :
    -Δ*(Penrose.push L⁻¹ v).dt+J*(Penrose.push L⁻¹ v).dψ =
      -(Δ-J)*v.p-lightP L Δ J*v.q := by
  unfold Penrose.push lightP
  field_simp
  ring

def polyakovDensity (α : ℝ) (Y : Trans) (vel grad : Tangent) : ℝ :=
  (2*Real.pi*α)⁻¹*pullback 1 Y vel grad

theorem canonical_minus_density (α κ a b : ℝ) (Y V D : Trans) :
    HasDerivAt (fun x => polyakovDensity α Y ⟨κ,x,V⟩ ⟨0,b,D⟩)
      (-κ/(2*Real.pi*α)) a := by
  let C := (-dot Y Y*κ^2+dot V V-dot D D)/2
  have E : (fun x => polyakovDensity α Y ⟨κ,x,V⟩ ⟨0,b,D⟩) =
      fun x => (2*Real.pi*α)⁻¹*(-κ*x+C) := by
    funext x
    dsimp [polyakovDensity,pullback,metric,C]
    ring
  rw [E]
  convert ((hasDerivAt_const_mul (-κ)).add_const C).const_mul ((2*Real.pi*α)⁻¹) using 1 <;>
    simp [div_eq_mul_inv,mul_comm]

theorem total_lightP {α : ℝ} (hα : 0<α) (κ : ℝ)
    (Y V D : ℝ → Trans) (a b : ℝ → ℝ) :
    (∫ σ in (0:ℝ)..2*Real.pi, -deriv (fun x => polyakovDensity α (Y σ)
      ⟨κ,x,V σ⟩ ⟨0,b σ,D σ⟩) (a σ)) = κ/α := by
  simp only [(canonical_minus_density ..).deriv,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul]
  field_simp [Real.pi_ne_zero,hα.ne']

def rescale (κ : ℝ) (v : Trans) : Trans := fun i => κ*v i

theorem dot_rescale (κ : ℝ) (v w : Trans) : dot (rescale κ v) (rescale κ w)=κ^2*dot v w := by
  simp only [dot,rescale,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Conformal-gauge τ has x⁺=κτ; V and a are now derivatives with respect
to x⁺. The positive overall normalization in the Lagrangian does not alter
the equation of motion. Deriving it this way fixes the relative σ coefficient. -/
theorem lighttime_density {κ : ℝ} (hκ : 0<κ) (α a b : ℝ) (Y V D : Trans) :
    polyakovDensity α Y ⟨κ,κ*a,rescale κ V⟩ ⟨0,b,D⟩ =
    ((2*Real.pi*α)⁻¹*κ^2)*pullback (1/κ^2) Y ⟨1,a,V⟩ ⟨0,b,D⟩ := by
  simp only [polyakovDensity,pullback,metric,dot_rescale]
  field_simp [hκ.ne']

def stringGradient (α L Δ J : ℝ) := 1/(α*lightP L Δ J)^2

theorem worldsheet_coefficient {α L Δ J κ : ℝ} (hα : 0<α) (hκ : 0<κ)
    (Y V D : ℝ → Trans) (a b : ℝ → ℝ)
    (hp : (∫ σ in (0:ℝ)..2*Real.pi, -deriv (fun x => polyakovDensity α (Y σ)
      ⟨κ,x,V σ⟩ ⟨0,b σ,D σ⟩) (a σ)) = lightP L Δ J) (y v d : Trans) (u w : ℝ) :
    polyakovDensity α y ⟨κ,κ*u,rescale κ v⟩ ⟨0,w,d⟩ =
      ((2*Real.pi*α)⁻¹*κ^2)*pullback (stringGradient α L Δ J) y ⟨1,u,v⟩ ⟨0,w,d⟩ := by
  rw [total_lightP hα] at hp
  have h : α*lightP L Δ J=κ := by rw [←hp]; field_simp
  rw [lighttime_density hκ,stringGradient,h]

def bmnCharge (n : ℕ) : ℝ := (n:ℝ)+1

/-- Exact finite-J difference from the strict BMN gradient, using the actual
integrated magnetic flux and conventional gYM²=4πg_s. E denotes Δ−J. -/
theorem finite_string_gradient {gs α L r J E : ℝ} {N : ℕ}
    (hg : 0<gs) (hα : 0<α) (hL : 0<L) (hr : 0<r) (hJ : 0<J) (hE : 2*J+E ≠ 0)
    (flux : magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N) :
    stringGradient α L (J+E) J = ((4*Real.pi*gs*N)/J^2)/(1+E/(2*J))^2 := by
  have R := (quantized_flux_iff_charge hg hr 1 (L^4) N).mp flux
  rw [stringGradient,lightP]
  have h2 : 1+E/(2*J)=(2*J+E)/(2*J) := by field_simp
  rw [h2,show J+E+J=2*J+E by ring]
  simp only [mul_pow,div_pow,←pow_mul]
  field_simp [hE,hα.ne',hJ.ne',hL.ne']
  first | linear_combination R | linear_combination 4*R | (ring_nf at R ⊢; nlinarith)

/-- A finite-energy family with λ/J²→g has the required worldsheet gradient
limit. Neither an assumed string dispersion nor differentiation in J is used. -/
theorem gradient_BMN_limit {gs α r : ℝ} {g E₀ : ℝ} {N : ℕ → ℕ} {L E : ℕ → ℝ}
    (hg : 0<gs) (hα : 0<α) (hr : 0<r) (hL : ∀ n,0<L n)
    (hsum : ∀ n, 2*bmnCharge n+E n ≠ 0)
    (hflux : ∀ n, magneticFiveFlux gs 1 (L n^4) r=(2*Real.pi)^4*α^2*N n)
    (hE : Tendsto E atTop (𝓝 E₀))
    (hlam : Tendsto (fun n => (4*Real.pi*gs*N n)/(bmnCharge n)^2) atTop (𝓝 g)) :
    Tendsto (fun n => stringGradient α (L n) (bmnCharge n+E n) (bmnCharge n)) atTop (𝓝 g) := by
  have invJ : Tendsto (fun n => 1/bmnCharge n) atTop (𝓝 (0:ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have e : Tendsto (fun n => E n/(2*bmnCharge n)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using ((hE.mul invJ).div_const 2)
  have one : Tendsto (fun n => (1+E n/(2*bmnCharge n))^2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add e).pow 2
  simp_rw [fun n => finite_string_gradient hg hα (hL n) hr
    (show 0<bmnCharge n by unfold bmnCharge; positivity) (hsum n) (hflux n)]
  simpa [Pi.div_def] using hlam.div one (by norm_num)

end AdS5CFT4.Perturbative.PPWave
#print axioms AdS5CFT4.Perturbative.PPWave.worldsheet_coefficient
#print axioms AdS5CFT4.Perturbative.PPWave.gradient_BMN_limit
