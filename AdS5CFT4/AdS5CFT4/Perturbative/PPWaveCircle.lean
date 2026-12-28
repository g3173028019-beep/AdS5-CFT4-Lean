import AdS5CFT4.Perturbative.PPWaveWorldsheet

/-! # Measured closed worldsheet: canonical coefficient of a Fourier pair

No Fourier orthogonality is built into the reduced Hamiltonian: integrate the
literal quadratic density over the worldsheet circle first. The zero mode
is not a sine/cosine pair and must remain separate. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPWave
open Real intervalIntegral
open scoped Interval
set_option linter.unusedSimpArgs false

theorem circle_gram (m : ℕ) (hm : m≠0) :
    (∫ s in (0:ℝ)..2*π, cos ((m:ℝ)*s)^2)=π ∧
    (∫ s in (0:ℝ)..2*π, sin ((m:ℝ)*s)^2)=π ∧
    (∫ s in (0:ℝ)..2*π, sin ((m:ℝ)*s)*cos ((m:ℝ)*s))=0 := by
  have h : (m:ℝ)≠0 := by exact_mod_cast hm
  have hs : sin ((m:ℝ)*(2*π))=0 := by simpa using Real.sin_add_nat_mul_two_pi 0 m
  have C := integral_comp_mul_left (fun x : ℝ => cos x^2) (a:=0) (b:=2*π) h
  have S := integral_comp_mul_left (fun x : ℝ => sin x^2) (a:=0) (b:=2*π) h
  have T := integral_comp_mul_left (fun x : ℝ => sin x*cos x) (a:=0) (b:=2*π) h
  rw [C,S,T,integral_cos_sq,integral_sin_sq,integral_sin_mul_cos₁]
  simp [hs,smul_eq_mul,h]
  field_simp [h]

theorem harmonic_sq_integral (m : ℕ) (hm : m≠0) (u v : ℝ) :
    (∫ s in (0:ℝ)..2*π, harmonic m u v s ^ 2)=π*(u^2+v^2) := by
  obtain ⟨hC,hS,hT⟩ := circle_gram m hm
  have E (s : ℝ) : harmonic m u v s^2 = u^2*cos (m*s)^2 +
      ((2*u*v)*(sin (m*s)*cos (m*s)) + v^2*sin (m*s)^2) := by unfold harmonic; ring
  simp_rw [E]
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
    integral_add (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
    integral_const_mul,integral_const_mul,integral_const_mul,hC,hT,hS]
  ring

/-- The measured Lagrangian for one positive Fourier mode with independent
real cosine/sine amplitudes, at an arbitrary instantaneous position/velocity. -/
def modeLagrangian (m : ℕ) (g u v du dv : ℝ) : ℝ :=
  (∫ σ in 0..2*π, density g (harmonic m u v σ) (harmonic m du dv σ)
    (deriv (harmonic m u v) σ)) / (2*π)

theorem mode_lagrangian_eq (m : ℕ) (hm : m≠0) (g u v du dv : ℝ) :
    modeLagrangian m g u v du dv =
      ((du^2+dv^2)-(1+g*m^2)*(u^2+v^2))/4 := by
  have D : deriv (harmonic (m:ℝ) u v) = harmonic m (m*v) (-m*u) :=
    funext (fun s => (harmonic_deriv ..).deriv)
  have C (a b : ℝ) : Continuous (fun σ => harmonic (m:ℝ) a b σ^2) := by unfold harmonic; fun_prop
  have C₂ : Continuous (fun σ => g*harmonic (m:ℝ) (m*v) (-m*u) σ^2) := (C _ _).const_mul g
  have C₁ : Continuous (fun σ => harmonic (m:ℝ) du dv σ^2 - g*harmonic (m:ℝ) (m*v) (-m*u) σ^2) :=
    (C _ _).sub C₂
  unfold modeLagrangian density
  rw [D,integral_div,integral_sub (C₁.intervalIntegrable 0 (2*π)) ((C u v).intervalIntegrable 0 (2*π)),
    integral_sub ((C du dv).intervalIntegrable 0 (2*π)) (C₂.intervalIntegrable 0 (2*π)),integral_const_mul]
  simp only [harmonic_sq_integral m hm]
  field_simp [Real.pi_ne_zero]
  ring

/-- Legendre transform of the reduced density. The angular integration places
the canonical momenta at Pᵤ=du/2, Pᵥ=dv/2. -/
theorem reduced_hamiltonian (m : ℕ) (hm : m≠0) (g u v pu pv : ℝ) :
    pu*(2*pu)+pv*(2*pv)-modeLagrangian m g u v (2*pu) (2*pv) =
      pu^2+pv^2+(1+g*m^2)*(u^2+v^2)/4 := by
  rw [mode_lagrangian_eq m hm]
  ring

/-- Dimensionless canonical quadratures Q′=√ω u, P′=2p/√ω.
This relates the worldsheet Hamiltonian to the explicit Fock normalization. -/
theorem scale_oscillator (w u p : ℝ) (hw : 0<w) :
    p^2+w^2*u^2/4 = w/4*((Real.sqrt w*u)^2+(2*p/Real.sqrt w)^2) := by
  have hw' : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  rw [mul_pow,div_pow, Real.sq_sqrt hw.le]
  field_simp [hw.ne']
  ring

end AdS5CFT4.Perturbative.PPWave
#print axioms AdS5CFT4.Perturbative.PPWave.mode_lagrangian_eq
#print axioms AdS5CFT4.Perturbative.PPWave.reduced_hamiltonian
