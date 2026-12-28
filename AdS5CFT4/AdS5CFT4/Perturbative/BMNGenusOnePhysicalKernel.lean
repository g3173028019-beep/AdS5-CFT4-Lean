import AdS5CFT4.Perturbative.BMNGenusOneIntegerModes

/-! # The source BMN continuum interaction and its actual resonant sum

Source hep-th/0212269 (14),(18),(24),(27): continuum, two distinct
impurities, one-loop gauge Hamiltonian h=h₀+g₂(h₊+h₋),
λ′/(4π²) times h, g₂=J²/N. The continuum matrix elements and
second-order energy readout are physical inputs (the finite J
continuum-limit convergence itself is not asserted). The free
scalar product used to isolate matrix elements is not the exact
interacting Hermitian metric. Evaluate their *product* over the
actual integer double-trace modes, not an assumed modulus square.

At the isolated daughter resonances the summed density has a
continuous removable extension with value zero. This does not
rule out genus-two triple-trace degenerate perturbation issues.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNGenusOne
open Real Set Filter
open scoped Topology BigOperators

def reflectionSin (n : ℕ) (t : ℝ) := sin (π*n*(1-t))

def splitAmplitude (n : ℕ) (m : ℤ) (t : ℝ) :=
  -4*(m:ℝ)*(reflectionSin n t)^2/(t*sqrt t*((n:ℝ)-(m:ℝ)/t))

def joinAmplitude (n : ℕ) (m : ℤ) (t : ℝ) :=
  4*(1-t)*(n:ℝ)*(reflectionSin n t)^2/(sqrt t*((n:ℝ)-(m:ℝ)/t))

def gapEnergy (n : ℕ) (m : ℤ) (t : ℝ) :=
  4*π^2*((n:ℝ)^2-((m:ℝ)/t)^2)

def physicalMode (n : ℕ) (m : ℤ) (t : ℝ) :=
  joinAmplitude n m t*splitAmplitude n m t/gapEnergy n m t

def prefactor (n : ℕ) (t : ℝ) :=
  -4*(1-t)*(n:ℝ)*t^2*sin (π*((n:ℝ)*t))^4/π^2

theorem reflection_sin_sq (n : ℕ) (t : ℝ) :
    (reflectionSin n t)^2=sin (π*((n:ℝ)*t))^2 := by
  unfold reflectionSin
  rw [show π*(n:ℝ)*(1-t)=(n:ℝ)*π-π*((n:ℝ)*t) by ring,sin_nat_mul_pi_sub]
  rw [neg_sq,mul_pow,←pow_mul,show n*2=2*n by omega,pow_mul]
  norm_num

theorem physical_mode_identity (n : ℕ) (m : ℤ) {t : ℝ} (ht : 0<t)
    (h : Regular ((n:ℝ)*t)) :
    physicalMode n m t=prefactor n t*rationalMode ((n:ℝ)*t) m := by
  have T : sqrt t≠0 := (sqrt_pos_of_pos ht).ne'
  have P : (n:ℝ)*t-(m:ℝ)≠0 := sub_ne_zero.mpr (h.2 m)
  have Q : (n:ℝ)*t+(m:ℝ)≠0 := by
    have H:=h.2 (-m)
    push_cast at H
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr H
  have A : (n:ℝ)-(m:ℝ)/t=((n:ℝ)*t-m)/t := by field_simp <;>ring
  have B : (n:ℝ)^2-((m:ℝ)/t)^2=
      (((n:ℝ)*t-m)*((n:ℝ)*t+m))/t^2 := by field_simp <;>ring
  unfold physicalMode joinAmplitude splitAmplitude gapEnergy prefactor rationalMode
  rw [reflection_sin_sq,A,B]
  field_simp [ht.ne',P,Q,T,Real.pi_ne_zero]
  ring_nf
  all_goals
    rw [sq_sqrt ht.le]
    ring

theorem actual_physical_summable (n : ℕ) {t : ℝ} (ht : 0<t)
    (h : Regular ((n:ℝ)*t)) : Summable (fun m:ℤ=>physicalMode n m t) := by
  apply ((rational_summable ((n:ℝ)*t)).mul_left (prefactor n t)).congr
  intro m
  exact (physical_mode_identity n m ht h).symm

def smoothKernel (n : ℕ) (t : ℝ) :=
  t*(1-t)*sin (π*((n:ℝ)*t))^2
  +(1-t)*sin (π*((n:ℝ)*t))^3*cos (π*((n:ℝ)*t))/(π*n)
  -2*π*n*t^2*(1-t)*sin (π*((n:ℝ)*t))*cos (π*((n:ℝ)*t))

theorem actual_smooth_nonresonant (n : ℕ) (hn : 0<n) {t : ℝ} (ht : 0<t)
    (h : Regular ((n:ℝ)*t)) :
    (∑' m:ℤ,physicalMode n m t)=smoothKernel n t := by
  simp_rw [physical_mode_identity n _ ht h]
  rw [tsum_mul_left,actual_integer_mode_sum h]
  have N : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold prefactor
  rw [show (-4)*(1-t)*(n:ℝ)*t^2*sin (π*((n:ℝ)*t))^4/π^2*
       (-4*((n:ℝ)*t)*(∑' m:ℕ,weightedMode ((n:ℝ)*t) m)) =
      (16*(1-t)*(n:ℝ)*t^2*((n:ℝ)*t)/π^2)*
       (sin (π*((n:ℝ)*t))^4*(∑' m:ℕ,weightedMode ((n:ℝ)*t) m)) by ring]
  rw [actual_summed_mode h]
  unfold smoothKernel
  field_simp [N,ht.ne',Real.pi_ne_zero]
  ring

theorem resonant_mode_zero (n : ℕ) (t : ℝ) (h : ∃ k:ℤ,(n:ℝ)*t=(k:ℝ)) :
    (∀ m:ℤ,physicalMode n m t=0) ∧ smoothKernel n t=0 := by
  obtain ⟨k,E⟩:=h
  have S : sin (π*((n:ℝ)*t))=0 := by rw [E,mul_comm];exact sin_int_mul_pi k
  have F : (reflectionSin n t)^2=0 := by rw [reflection_sin_sq,S];norm_num
  constructor
  · intro m
    simp [physicalMode,joinAmplitude,splitAmplitude,F]
  · simp [smoothKernel,S]

/-- The resummed energy integrand equals a smooth function even at
the isolated resonant daughter lengths, using the zero extension
of the numerator's higher-order cancellation. -/
theorem full_mode_density (n : ℕ) (hn : 0<n) {t : ℝ} (ht : 0<t) :
    (∑' m:ℤ,physicalMode n m t)=smoothKernel n t := by
  by_cases R : Regular ((n:ℝ)*t)
  · exact actual_smooth_nonresonant n hn ht R
  · have P : 0<(n:ℝ)*t:=mul_pos (by exact_mod_cast hn) ht
    have H : ∃ k:ℤ,(n:ℝ)*t=(k:ℝ) := by
      by_contra! H
      exact R ⟨P,H⟩
    obtain ⟨E,F⟩:=resonant_mode_zero n t H
    simp [E,F]

theorem all_modes_summable (n : ℕ) (hn : 0<n) {t : ℝ} (ht : 0<t) :
    Summable (fun m:ℤ=>physicalMode n m t) := by
  by_cases R : Regular ((n:ℝ)*t)
  · exact actual_physical_summable n ht R
  · have P : 0<(n:ℝ)*t:=mul_pos (by exact_mod_cast hn) ht
    have H : ∃ k:ℤ,(n:ℝ)*t=(k:ℝ) := by
      by_contra! H
      exact R ⟨P,H⟩
    simp [(resonant_mode_zero n t H).1]

theorem continuous_smoothKernel (n : ℕ) : Continuous (smoothKernel n) := by
  unfold smoothKernel
  fun_prop

#print axioms physical_mode_identity
#print axioms full_mode_density
#print axioms all_modes_summable
end AdS5CFT4.Perturbative.BMNGenusOne
