import AdS5CFT4.Localization.IndexHaarMultiPower

/-! Positive real form of the exact complex Slater/Weyl moment,
including integrability, all-rank upper bound, and eventual equality,
for the multiplicities of an actual finite family of windings. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset MeasureTheory Complex SchurGas
open scoped ComplexConjugate

noncomputable def realDensity {N:ℕ} (x:Fin N→ℝ) : ℝ :=
  ‖ordinaryVander x‖^2/(N.factorial:ℝ)
noncomputable def traceSquare {N:ℕ} (i:ℕ) (x:Fin N→ℝ) : ℝ :=
  ‖IndexHaar.holD (i+1) x‖^2
noncomputable def momentIntegrand {K N:ℕ} (m:Fin K→ℕ) (x:Fin N→ℝ) : ℝ :=
  realDensity x * ∏i:Fin K,(traceSquare i.val x)^(m i)
noncomputable def realMoment (N:ℕ) {K:ℕ} (m:Fin K→ℕ) : ℝ :=
  ∫ x,momentIntegrand m x ∂angles N
noncomputable def factorialWeight {K:ℕ} (m:Fin K→ℕ) : ℝ :=
  ∏i:Fin K,((i.val+1:ℕ):ℝ)^(m i)*((m i).factorial:ℝ)

theorem moment_nonneg {K N:ℕ} (m:Fin K→ℕ) (x:Fin N→ℝ) :
    0 ≤ momentIntegrand m x := by unfold momentIntegrand realDensity traceSquare; positivity

theorem real_moment_factor {K N:ℕ} (m:Fin K→ℕ) (x:Fin N→ℝ) :
    (momentIntegrand m x:ℂ)=ordinaryDensity x*(traceWord (multiWord K m) x*
      conj (traceWord (multiWord K m) x)) := by
  rw [multi_trace,Complex.mul_conj']
  have H : ‖(∏i:Fin K,(IndexHaar.holD (i.val+1) x)^(m i))‖^2=
      ∏i:Fin K,(traceSquare i.val x)^(m i) := by
    rw [norm_prod,←Finset.prod_pow]
    apply prod_congr rfl
    intro i _
    rw [norm_pow]
    unfold traceSquare
    rw [←pow_mul,←pow_mul,mul_comm (m i) 2]
  rw [←Complex.ofReal_pow,congrArg Complex.ofReal H]
  unfold momentIntegrand ordinaryDensity realDensity
  rw [Complex.mul_conj']
  push_cast
  try rfl

theorem moment_integrable {K N:ℕ} (m:Fin K→ℕ) :
    Integrable (momentIntegrand m) (angles N) := by
  let W := word N (multiWord K m)
  have H := (mixed_state_i W W).div_const (N.factorial:ℂ)
  have L (x:Fin N→ℝ) : ((momentIntegrand m x:ℝ):ℂ)=evalWave x W*conj (evalWave x W)/(N.factorial:ℂ) := by
    rw [real_moment_factor,ordinaryDensity_wave,show W=word N (multiWord K m) from rfl,
      word_wave,map_mul]
    unfold traceWord
    ring
  have h : Integrable (fun x:Fin N→ℝ=>(momentIntegrand m x:ℂ)) (angles N) := by
    simpa only [L] using H
  simpa using h.re

theorem realMoment_pair (N:ℕ) {K:ℕ} (m:Fin K→ℕ) :
    (realMoment N m:ℂ)=pair (word N (multiWord K m)) (word N (multiWord K m)) := by
  unfold realMoment
  rw [←integral_complex_ofReal]
  simp_rw [real_moment_factor]
  exact ordinary_word_norm (multiWord K m)

theorem cycle_real {K:ℕ} (m:Fin K→ℕ) :
    (factorialWeight m:ℂ)=cycleWeight (multiWord K m) := by
  unfold factorialWeight
  rw [multi_cycle]
  simp only [Complex.ofReal_prod,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]

theorem realMoment_nonneg (N:ℕ) {K:ℕ} (m:Fin K→ℕ) : 0≤realMoment N m :=
  integral_nonneg (moment_nonneg m)

theorem realMoment_upper (N:ℕ) {K:ℕ} (m:Fin K→ℕ) :
    realMoment N m≤factorialWeight m := by
  have H:=word_pair_upper N (multiWord K m) (fun l hl=>(multi_bounds K m l hl).1)
  rw [←realMoment_pair,←cycle_real] at H
  exact H

theorem realMoment_stable (N:ℕ) {K:ℕ} (m:Fin K→ℕ) (h:(multiWord K m).sum≤N) :
    realMoment N m=factorialWeight m := by
  have hp : ∀ l∈multiWord K m,0<l := fun l hl=>(multi_bounds K m l hl).1
  have H:=actual_word_pair N (multiWord K m) (multiWord K m) hp hp h
  simp only [momentRule_cycle,List.Perm.refl,ite_true] at H
  rw [←realMoment_pair,←cycle_real] at H
  exact Complex.ofReal_inj.mp H

#print axioms moment_integrable
#print axioms realMoment_upper
#print axioms realMoment_stable
end AdS5CFT4.Localization.IndexHaarStable
