import AdS5CFT4.Localization.IndexHaarFockOperators
import AdS5CFT4.Localization.IndexHaarWinding

/-! True circular Slater representation of the unit-weight labeled Fock
shift. No Gaussian derivative or Schur thermal occupation is used. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Complex Finset Finsupp MeasureTheory
open scoped ComplexConjugate
open SchurGas IndexHaar

def intTuple {N:ℕ} (a:Tuple N) : Fin N→ℤ := fun i => (a i:ℤ)

noncomputable def evalWave {N:ℕ} (x:Fin N→ℝ) : State N→ₗ[ℂ] ℂ :=
  lift (fun a => slater (intTuple a) x)

@[simp] theorem eval_basis {N:ℕ} (a:Tuple N) (x:Fin N→ℝ) :
    evalWave x (basis a)=slater (intTuple a) x := lift_basis _ _

theorem U_wave_basis {N:ℕ} (l:ℕ) (a:Tuple N) (x:Fin N→ℝ) :
    evalWave x (U N l (basis a))=holD l x*evalWave x (basis a) := by
  rw [U_basis,map_sum,eval_basis,actual_shiftD]
  apply sum_congr rfl
  intro i hi
  rw [eval_basis]
  congr 1
  funext j
  by_cases h:j=i <;> simp [intTuple,raiseAt,shiftD,h]

theorem U_wave {N:ℕ} (l:ℕ) (F:State N) (x:Fin N→ℝ) :
    evalWave x (U N l F)=holD l x*evalWave x F := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF,hG,mul_add]
  | single a c =>
    rw [← Finsupp.smul_single_one]
    change evalWave x (U N l (c • basis a))=_
    simp only [map_smul,smul_eq_mul]
    rw [U_wave_basis]
    change c*(holD l x*evalWave x (basis a))=holD l x*(c*evalWave x (basis a))
    ring

theorem eval_bad {N:ℕ} (a:Tuple N) (h : ¬Function.Injective a) (x:Fin N→ℝ) :
    evalWave x (basis a)=0 := by
  rw [eval_basis]
  apply slater_absent
  intro he
  apply h
  intro i j hij
  apply he
  simp [intTuple,hij]

noncomputable def clean {N:ℕ} : State N→ₗ[ℂ] State N :=
  lift (fun a => if Function.Injective a then basis a else 0)

theorem clean_basis {N:ℕ} (a:Tuple N) :
    clean (basis a)=if Function.Injective a then basis a else 0 := lift_basis _ _

theorem clean_wave {N:ℕ} (F:State N) (x:Fin N→ℝ) :
    evalWave x (clean F)=evalWave x F := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [hF,hG]
  | single a c =>
    rw [← Finsupp.smul_single_one]
    change evalWave x (clean (c • basis a))=evalWave x (c • basis a)
    rw [map_smul,map_smul,map_smul,clean_basis]
    by_cases h:Function.Injective a
    · simp [h]
    · simp [h,eval_bad a h]

theorem phase_norm (x:ℝ) : ‖phase x‖=1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem winding_lower (l:ℕ) (p:ℤ) (x:ℝ) :
    conj (phase x^l)*orbit p x=orbit (p-(l:ℤ)) x := by
  have H := winding_shift l (p-(l:ℤ)) x
  rw [sub_add_cancel] at H
  have hu : conj (phase x^l)*(phase x^l)=1 := by
    rw [Complex.conj_mul']
    simp [norm_pow,phase_norm]
  rw [← H,← mul_assoc,hu,one_mul]

def shiftIntDown {N:ℕ} (k:ℕ) (a:Fin N→ℤ) (i:Fin N) : Fin N→ℤ :=
  Function.update a i (a i-(k:ℤ))

theorem lowerProduct {N:ℕ} (k:ℕ) (a:Fin N→ℤ) (x:Fin N→ℝ)
    (s:Equiv.Perm (Fin N)) (i:Fin N) :
    (∏ j,orbit (shiftIntDown k a i j) (x (s j)))=
      conj (phase (x (s i))^k)*∏ j,orbit (a j) (x (s j)) := by
  have E : (∏ j∈univ.erase i,orbit (shiftIntDown k a i j) (x (s j)))=
      ∏ j∈univ.erase i,orbit (a j) (x (s j)) := by
    apply prod_congr rfl; intro j hj
    simp [shiftIntDown,ne_of_mem_erase hj]
  rw [← mul_prod_erase univ (fun j=>orbit (shiftIntDown k a i j) (x (s j))) (mem_univ i),
    ← mul_prod_erase univ (fun j=>orbit (a j) (x (s j))) (mem_univ i),E]
  simp only [shiftIntDown,Function.update_self,← winding_lower]
  ring

theorem actual_lower {N:ℕ} (k:ℕ) (a:Fin N→ℤ) (x:Fin N→ℝ) :
    conj (holD k x)*slater a x=∑ i,slater (shiftIntDown k a i) x := by
  rw [slater_columns,Finset.mul_sum]
  calc
    _ = ∑ s:Equiv.Perm (Fin N),∑ i:Fin N,SchurGas.sign s*∏ j,orbit
      (shiftIntDown k a i j) (x (s j)) := by
      apply sum_congr rfl; intro s hs
      have E : conj (holD k x)=∑ i:Fin N,conj (phase (x (s i))^k) := by
        rw [show holD k x=∑ i:Fin N,phase (x (s i))^k from (Equiv.sum_comp s _).symm,map_sum]
      rw [E,Finset.sum_mul]
      apply sum_congr rfl; intro i hi
      rw [lowerProduct]; ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro i hi
      exact (slater_columns (shiftIntDown k a i) x).symm

theorem lower_int_eq {N:ℕ} (k:ℕ) (a:Tuple N) (i:Fin N) (h:k≤a i) :
    intTuple (lowerAt i k a)=shiftIntDown k (intTuple a) i := by
  funext j
  by_cases he:j=i
  · subst j; simp [lowerAt,shiftIntDown,intTuple,Int.ofNat_sub h]
  · simp [lowerAt,shiftIntDown,intTuple,he]

#print axioms U_wave
#print axioms clean_wave
#print axioms actual_lower
end AdS5CFT4.Localization.IndexHaarStable
