import AdS5CFT4.Gauge.FreeScalarShear

/-! # Free abelian gauge-field T₁₂ two-point function, from the Green kernel

The only physical input here is the Feynman-gauge free photon covariance
δ_ab κ/|x−y|² and Gaussian Wick. The antisymmetrized field-strength contractions
and the stress normalization are outputs. All diagonal and off-diagonal
second derivatives are computed off the singular source. -/
namespace AdS5CFT4.Gauge.FreeVector
noncomputable section
open scoped BigOperators Topology
open Filter

def axisShift (r : Point) (μ : Space) (u : ℝ) : Point := fun ν => r ν + if ν=μ then u else 0
def rSquare (r : Point) : ℝ := ∑ μ, r μ ^ 2
def G (κ : ℝ) (r : Point) := κ/rSquare r
def part (μ : Space) (f : Point → ℝ) (r : Point) := deriv (fun u => f (axisShift r μ u)) 0

theorem rSquare_shift (r : Point) (μ : Space) (u : ℝ) :
    rSquare (axisShift r μ u) = rSquare r + 2*r μ*u + u^2 := by
  have h (ν : Space) : (axisShift r μ u ν)^2 =
      (r ν)^2 + if ν=μ then 2*r μ*u+u^2 else 0 := by
    by_cases e : ν=μ <;> simp [axisShift,e] <;> ring
  simp only [rSquare,h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  ring

theorem dR (r : Point) (μ : Space) :
    HasDerivAt (fun u => rSquare (axisShift r μ u)) (2*r μ) 0 := by
  simp_rw [rSquare_shift]
  have h := (((hasDerivAt_id (0:ℝ)).const_mul (2*r μ)).const_add (rSquare r)).add
    (hasDerivAt_pow 2 (0:ℝ))
  simpa using! h

theorem green_first (κ : ℝ) (r : Point) (hr : rSquare r ≠ 0) (ν : Space) :
    part ν (G κ) r = -2*κ*r ν/(rSquare r)^2 := by
  have z : rSquare (axisShift r ν 0) = rSquare r := by simp [rSquare_shift]
  have h := ((hasDerivAt_const (0:ℝ) κ).fun_div (dR r ν) (z ▸ hr)).deriv
  change deriv (fun u => κ / rSquare (axisShift r ν u)) 0 = _
  rw [h,z]; ring

theorem comp_deriv (r : Point) (μ ν : Space) :
    HasDerivAt (fun u => axisShift r μ u ν) (delta μ ν : ℝ) 0 := by
  by_cases e : ν=μ
  · subst ν; simpa [axisShift,delta] using (hasDerivAt_id (0:ℝ)).const_add (r μ)
  · simpa [axisShift,delta,e,Ne.symm e] using hasDerivAt_const (0:ℝ) (r ν)

/-- The minus sign is the derivative at the second insertion y (r=x−y). -/
theorem green_cross (κ : ℝ) (r : Point) (hr : rSquare r ≠ 0) (μ ν : Space) :
    -part μ (part ν (G κ)) r = 2*κ*(delta μ ν : ℝ)/(rSquare r)^2 -
      8*κ*r μ*r ν/(rSquare r)^3 := by
  have z : rSquare (axisShift r μ 0) = rSquare r := by simp [rSquare_shift]
  have u : axisShift r μ 0 ν = r ν := by simp [axisShift]
  have ev : ∀ᶠ s in 𝓝 (0:ℝ), rSquare (axisShift r μ s) ≠ 0 :=
    (dR r μ).continuousAt.eventually_ne (z ▸ hr)
  have eq : (fun s => part ν (G κ) (axisShift r μ s)) =ᶠ[𝓝 0]
      (fun s => -2*κ*axisShift r μ s ν / rSquare (axisShift r μ s)^2) :=
    ev.mono fun s hs => green_first κ _ hs ν
  have h := (((comp_deriv r μ ν).const_mul (-2*κ)).fun_div ((dR r μ).pow 2)
    (pow_ne_zero 2 (by simpa only [z] using hr))).deriv
  change -deriv (fun s => part ν (G κ) (axisShift r μ s)) 0 = _
  rw [eq.deriv_eq]
  change -(deriv (fun s => -2*κ*axisShift r μ s ν / rSquare (axisShift r μ s)^2) 0) = _
  simp only [Pi.pow_apply] at h
  rw [h]; simp only [z,u,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [hr]
  <;> ring

def axis (t : ℝ) : Point := fun μ => if μ=0 then t else 0

theorem axis_rSquare (t : ℝ) : rSquare (axis t) = t^2 := by
  simp [rSquare,axis,Fin.sum_univ_four]
private def diag (κ t : ℝ) (μ ν : Space) :=
  if μ=ν then (if μ=0 then (-6:ℝ) else 2)*κ/t^4 else 0

theorem axial_cov (κ t : ℝ) (ht : t ≠ 0) (μ ν : Space) :
    -part μ (part ν (G κ)) (axis t) = diag κ t μ ν := by
  rw [green_cross _ _ (by rw [axis_rSquare]; exact pow_ne_zero _ ht), axis_rSquare]
  by_cases e : μ=ν
  · subst ν; by_cases z : μ=0 <;> simp [delta,diag,axis,z] <;> field_simp [ht] <;> ring
  · by_cases z : μ=0
    · subst μ; simp [delta,diag,axis,e,Ne.symm e]
    · simp [delta,diag,axis,e,z]

/-- True free photon-derivative covariance, with vector indices b,d. -/
def photonD (κ t : ℝ) (a b c d : Space) := (delta b d : ℝ)*(-part a (part c (G κ)) (axis t))
def FF (κ t : ℝ) (a b c d : Space) :=
  photonD κ t a b c d - photonD κ t a b d c - photonD κ t b a c d + photonD κ t b a d c
def vectorShear (κ t : ℝ) := ∑ ρ : Space, ∑ σ : Space,
  (FF κ t 1 ρ 1 σ * FF κ t 2 ρ 2 σ + FF κ t 1 ρ 2 σ * FF κ t 2 ρ 1 σ)

theorem vector_shear_value (κ t : ℝ) (ht : t ≠ 0) : vectorShear κ t = 32*κ^2/t^8 := by
  simp only [vectorShear,FF,photonD,axial_cov κ t ht,Fin.sum_univ_four]
  norm_num [delta,diag]
  <;> ring

theorem vector_CT (t : ℝ) (ht : t ≠ 0) :
    2*t^8*vectorShear (1/(4*Real.pi^2)) t = 4/Real.pi^4 := by
  rw [vector_shear_value _ _ ht]
  field_simp [ht, Real.pi_ne_zero]
  <;> ring

#print axioms green_cross
#print axioms vector_CT
end
end AdS5CFT4.Gauge.FreeVector
