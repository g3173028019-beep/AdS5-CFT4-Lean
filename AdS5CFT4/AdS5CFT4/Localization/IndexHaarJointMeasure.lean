import AdS5CFT4.Localization.IndexHaarFockRecurrence

/-! Bind the complete fixed-charge moment recursion to the ordinary
periodic U(N) Haar-Weyl density. The common anti-periodic Slater phase
has exact unit norm and cancels, with no Schur gas thermal weights. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Matrix Complex Finset MeasureTheory
open scoped ComplexConjugate
open SchurGas IndexHaar

noncomputable def ordinaryVander {N:ℕ} (x:Fin N→ℝ) : ℂ :=
  (vandermonde (fun i=>phase (x i))).det

noncomputable def ordinaryDensity {N:ℕ} (x:Fin N→ℝ) : ℂ :=
  ordinaryVander x*conj (ordinaryVander x)/(N.factorial:ℂ)

noncomputable def ordinaryExpect {N:ℕ} (f:(Fin N→ℝ)→ℂ) : ℂ :=
  ∫ x,ordinaryDensity x*f x ∂angles N

theorem vacuum_slater {N:ℕ} (x:Fin N→ℝ) :
    evalWave x (vacuum N)=(∏ i,orbit 0 (x i))*ordinaryVander x := by
  rw [vacuum,eval_basis]
  unfold slater ordinaryVander
  have E : Matrix.of (fun i j:Fin N=>orbit (intTuple (sea N) j) (x i)) =
      Matrix.of (fun i j:Fin N=>orbit 0 (x i)*(vandermonde (fun p=>phase (x p))) i j) := by
    ext i j
    simp only [Matrix.of_apply,Matrix.vandermonde_apply]
    rw [mul_comm,winding_shift]
    simp [intTuple,sea]
  rw [E,det_mul_column]

theorem vacuum_phase_unit {N:ℕ} (x:Fin N→ℝ) :
    (∏ i,orbit 0 (x i))*conj (∏ i,orbit 0 (x i))=1 := by
  rw [map_prod,←prod_mul_distrib]
  apply prod_eq_one
  intro i hi
  rw [Complex.mul_conj',orbit_norm]
  norm_num

theorem ordinaryDensity_wave {N:ℕ} (x:Fin N→ℝ) :
    ordinaryDensity x=evalWave x (vacuum N)*conj (evalWave x (vacuum N))/(N.factorial:ℂ) := by
  rw [vacuum_slater,map_mul]
  unfold ordinaryDensity
  have H : ((∏ i,orbit 0 (x i))*ordinaryVander x)*
      (conj (∏ i,orbit 0 (x i))*conj (ordinaryVander x)) =
      ((∏ i,orbit 0 (x i))*conj (∏ i,orbit 0 (x i)))*
        (ordinaryVander x*conj (ordinaryVander x)) := by ring
  rw [H,vacuum_phase_unit,one_mul]

theorem ordinary_total (N:ℕ) : ordinaryExpect (fun _ : Fin N→ℝ=>1)=1 := by
  unfold ordinaryExpect
  simp_rw [ordinaryDensity_wave,mul_one]
  rw [integral_div,pair_integral,vacuum_pair_self,mul_one]
  exact div_self (by exact_mod_cast Nat.factorial_ne_zero N)

noncomputable def traceWord {N:ℕ} (L:List ℕ) (x:Fin N→ℝ) : ℂ :=
  (L.map (fun k=>holD k x)).prod

theorem ordinary_joint {N:ℕ} (L R:List ℕ) (hpL:∀ k∈L,0<k) (hpR:∀ k∈R,0<k)
    (hR:R.sum≤N) :
    ordinaryExpect (fun x:Fin N→ℝ=>traceWord L x*conj (traceWord R x)) =
      momentRule L R := by
  unfold ordinaryExpect
  have H (x:Fin N→ℝ) : ordinaryDensity x*(traceWord L x*conj (traceWord R x)) =
      evalWave x (word N L)*conj (evalWave x (word N R))/(N.factorial:ℂ) := by
    rw [ordinaryDensity_wave,word_wave,word_wave,map_mul]
    unfold traceWord
    ring
  simp_rw [H]
  rw [integral_div,pair_integral,actual_word_pair N L R hpL hpR hR]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero N)

#print axioms ordinary_total
#print axioms ordinary_joint
end AdS5CFT4.Localization.IndexHaarStable
