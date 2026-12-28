import AdS5CFT4.Localization.IndexHaarFockPair

/-! The unit-weight downward operator is the genuine adjoint of trace
multiplication on nonnegative orbital waves. Negative modes in the
untruncated Laurent product are independently orthogonal to these waves. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Complex Finset Finsupp MeasureTheory
open scoped ComplexConjugate
open SchurGas IndexHaar

theorem negative_orthogonal {N k:ℕ} (a b:Tuple N) (i:Fin N) (h:b i<k) :
    (∫ x,slater (intTuple a) x*conj (slater (shiftIntDown k (intTuple b) i) x) ∂angles N)=0 := by
  rw [actual_mixed]
  have H : (overlap (intTuple a) (shiftIntDown k (intTuple b) i)).det=0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro j
    have hn : intTuple a j ≠ shiftIntDown k (intTuple b) i i := by
      simp [intTuple,shiftIntDown]
      omega
    simp [overlap,hn]
  rw [H,mul_zero]

theorem adjoint_basis {N:ℕ} (k:ℕ) (a b:Tuple N) :
    pair (U N k (basis a)) (basis b)=pair (basis a) (D N k (basis b)) := by
  apply mul_left_cancel₀ (show (N.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero N)
  rw [←pair_integral,←pair_integral]
  simp_rw [U_wave,eval_basis]
  have E (x:Fin N→ℝ) : holD k x*slater (intTuple a) x*conj (slater (intTuple b) x)=
      slater (intTuple a) x*conj (conj (holD k x)*slater (intTuple b) x) := by
    simp only [map_mul,conj_conj]
    ring
  simp_rw [E,actual_lower,map_sum,Finset.mul_sum]
  rw [D_basis]
  simp_rw [map_sum,Finset.mul_sum]
  rw [integral_finsetSum _ (fun j hj=>mixed_i _ _)]
  have hi (j:Fin N) : Integrable (fun x=>
      slater (intTuple a) x*conj (evalWave x (if k≤b j then basis (lowerAt j k b) else 0))) (angles N) := by
    simpa only [eval_basis] using mixed_state_i (basis a) (if k≤b j then basis (lowerAt j k b) else 0)
  rw [integral_finsetSum _ (fun j _=>hi j)]
  apply sum_congr rfl
  intro j hj
  by_cases hb:k≤b j
  · simp [hb,lower_int_eq k b j hb]
  · simp [hb,negative_orthogonal a b j (by omega : b j<k)]

theorem pair_UD {N:ℕ} (k:ℕ) (F G:State N) :
    pair (U N k F) G=pair F (D N k G) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F H ihF ihH => simp [ihF,ihH]
  | single a c =>
    rw [←Finsupp.smul_single_one]
    change pair (U N k (c•basis a)) G=pair (c•basis a) (D N k G)
    simp only [map_smul,pair_smul_left]
    congr 1
    induction G using Finsupp.induction_linear with
    | zero => simp
    | add G H ihG ihH => simp [ihG,ihH]
    | single b z =>
      rw [←Finsupp.smul_single_one]
      change pair (U N k (basis a)) (z•basis b)=pair (basis a) (D N k (z•basis b))
      simp [adjoint_basis]

theorem pair_DU {N:ℕ} (k:ℕ) (F G:State N) :
    pair (D N k F) G=pair F (U N k G) := by
  rw [← pair_conj, ← pair_conj (U N k G),pair_UD]

theorem pair_wave_eq_right {N:ℕ} {F H:State N} (he : ∀ x,evalWave x F=evalWave x H) (G:State N) :
    pair G F=pair G H := by
  rw [←pair_conj,←pair_conj H,pair_wave_eq he]

theorem pair_clean_left {N:ℕ} (F G:State N) : pair (clean F) G=pair F G :=
  pair_wave_eq (clean_wave F) G

theorem pair_clean_right {N:ℕ} (F G:State N) : pair F (clean G)=pair F G :=
  pair_wave_eq_right (clean_wave G) F

#print axioms pair_UD
#print axioms pair_DU
end AdS5CFT4.Localization.IndexHaarStable
