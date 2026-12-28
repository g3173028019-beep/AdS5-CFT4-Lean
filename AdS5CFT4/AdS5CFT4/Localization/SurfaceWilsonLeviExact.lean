import AdS5CFT4.Localization.SurfaceWilsonLeviMeasure

/-! A finite Levi Wilson insertion on the original product Cartan
measure. All marked colors on one block are summed before dividing by
the total rank, not by the number of blocks. The block center phases
are arbitrary complex numbers; later specialized to the physical
surface holonomy convention. -/
noncomputable section
open MeasureTheory Polynomial Finset Matrix Real Complex
namespace AdS5CFT4.Localization.SurfaceWilson
open SphereYMHeat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def totalRank (n : ι → ℕ) : ℕ := ∑l,n l
def markKernel {n : ι → ℕ} (A a b : ℝ) (c : ι → ℂ) (x : LeviCartan n) : ℂ :=
  ∑ l, ∑ j : Fin (n l), c l *
     blockWeight A (markedSource l j a) (markedSource l j b) x

def measured (n : ι → ℕ) (A a b : ℝ) (c : ι → ℂ) : ℂ :=
  (Real.exp (A*a*b):ℂ) * (∫x, markKernel A a b c x ∂leviVolume n) /
    ((totalRank n:ℂ)*blockVacuum n A)

theorem marked_kernel_L1 {n : ι → ℕ} {A : ℝ} (H : 0<A) (a b : ℝ) (c : ι → ℂ) :
    Integrable (markKernel (n:=n) A a b c) (leviVolume n) := by
  unfold markKernel
  apply integrable_finsetSum
  intro l _
  apply integrable_finsetSum
  intro j _
  exact (block_integrable H (markedSource l j a) (markedSource l j b)).const_mul _

theorem marked_actual {n : ι → ℕ} {A : ℝ} (H : 0<A) (a b : ℝ) (c : ι → ℂ) :
    (∫x,markKernel A a b c x ∂leviVolume n) =
      ∑l,∑ j : Fin (n l), c l *
        blockIntegral A (markedSource l j a) (markedSource l j b) := by
  unfold markKernel
  rw [integral_finsetSum _ (fun l _ ↦ integrable_finsetSum _
      (fun j _ ↦ (block_integrable H (markedSource l j a) (markedSource l j b)).const_mul (c l)))]
  apply sum_congr rfl;intro l _
  rw [integral_finsetSum _ (fun j _ ↦ (block_integrable H (markedSource l j a) (markedSource l j b)).const_mul (c l))]
  simp_rw [integral_const_mul,blockIntegral]

theorem marked_sum {n : ι → ℕ} {A : ℝ} (H : 0<A) (l : ι) (a b : ℝ) :
    (∑ j : Fin (n l), blockIntegral A (markedSource l j a) (markedSource l j b)) /
      blockVacuum n A = ∑ j : Fin (n l), Complex.ofReal ((laguerre j).eval (-2*A*a*b)) := by
  rw [sum_div]
  simp_rw [block_marked H,←ofReal_div]
  rw [←ofReal_sum,←ofReal_sum,←sum_div,unit_Laguerre]
  have W : -(heatScale A*a*(heatScale A*b))=-2*A*a*b := by
    rw [show -(heatScale A*a*(heatScale A*b))=-(heatScale A)^2*a*b by ring,
       heatScale_sq H];ring
  rw [W,mul_div_cancel_left₀ _ (partition_pos _).ne']

/-- All ranks and all block decompositions. Eq.(4.96) independently
comes from the real Hermite Gram, not a low-rank interpolation. -/
theorem measured_exact {n : ι → ℕ} {A : ℝ} (H : 0<A) (a b : ℝ) (c : ι → ℂ) :
    measured n A a b c =
      ∑ l,c l*((Real.exp (A*a*b):ℂ) *
        (∑ j : Fin (n l), Complex.ofReal ((laguerre j).eval (-2*A*a*b))))/(totalRank n:ℂ) := by
  unfold measured
  rw [marked_actual H,mul_comm (totalRank n:ℂ),div_mul_eq_div_div]
  rw [mul_div_assoc,sum_div]
  simp_rw [←mul_sum,mul_div_assoc,marked_sum H]
  rw [sum_div,mul_sum]
  apply sum_congr rfl
  intro l _
  ring

theorem block_average {n : ι → ℕ} {A : ℝ} (H : 0<A) (hn : ∀l,0<n l)
    (a b : ℝ) (c : ι → ℂ) :
    measured n A a b c =
      ∑l, (n l:ℂ)/(totalRank n:ℂ)*c l*analyticZeroLoop (n l) (-2*A*a*b) := by
  rw [measured_exact H]
  apply sum_congr rfl;intro l _
  unfold analyticZeroLoop
  simp only [ofReal_div,ofReal_natCast,ofReal_mul,ofReal_sum]
  have E : -(-2*A*a*b)/2=A*a*b := by ring
  rw [E]
  have T : (n l:ℂ)≠0 := by exact_mod_cast (hn l).ne'
  field_simp [T]

#print axioms marked_kernel_L1
#print axioms marked_actual
#print axioms measured_exact
#print axioms block_average
end AdS5CFT4.Localization.SurfaceWilson
