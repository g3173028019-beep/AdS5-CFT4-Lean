import AdS5CFT4.Localization.SurfaceWilsonOriginalBlock
import AdS5CFT4.Localization.SurfaceWilsonLeviExact

/-! Reassemble the original center-phase carrying positive-heat
localized mixed Wilson/surface integral across every finite Levi block.
This measures the literal original two-heat kernel with one color
changed by one, not merely a postulated sum of Wilson expectations. -/
noncomputable section
open MeasureTheory Finset Matrix Real Complex
namespace AdS5CFT4.Localization.SurfaceWilson
open SphereYMHeat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def originalLeviWeight {n : ι → ℕ} (A B : ℝ) (α β : ι → ℝ)
    (d x : LeviCartan n) : ℂ :=
  ∏ l, originalWeight A B (α l) (β l) (d l) (x l)

def originalLeviIntegral {n : ι → ℕ} (A B : ℝ) (α β : ι → ℝ)
    (d : LeviCartan n) : ℂ :=
  ∫ x,originalLeviWeight A B α β d x ∂leviVolume n

theorem originalLevi_i {n : ι → ℕ} {A B : ℝ} (H : 0<A+B) (α β : ι → ℝ) (d : LeviCartan n) :
    Integrable (originalLeviWeight A B α β d) (leviVolume n) := by
  unfold originalLeviWeight leviVolume
  exact Integrable.fintype_prod_dep (E:=fun l ↦cartan (n l))
    (μ:=fun l ↦ (volume:Measure (cartan (n l))))
    (f:=fun l ↦originalWeight A B (α l) (β l) (d l))
    (fun l ↦ originalWeight_i H (α l) (β l) (d l))

def centerSuppression (n : ι → ℕ) (A B : ℝ) (β : ι → ℝ) : ℂ :=
  ∏l,Complex.exp (Complex.ofReal (-((4*π*β l)^2)*(n l)/(4*(A+B))))

theorem suppression_ne_zero (n : ι → ℕ) (A B : ℝ) (β : ι → ℝ) :
    centerSuppression n A B β≠0 := by
  apply prod_ne_zero_iff.mpr;intro l _
  exact Complex.exp_ne_zero _

theorem originalLevi_read {n : ι → ℕ} (hn : ∀l,0<n l) {A B : ℝ} (H : 0<A+B)
    (α β : ι → ℝ) (d : LeviCartan n) :
    originalLeviIntegral A B α β d =
      (∏l, ∏ i, completedScalar A B (α l) (β l) (d l i)) *
        (centerSuppression n A B β *
          blockIntegral (A+B) ((B/(A+B)) • d) ((-A/(A+B)) • d)) := by
  unfold originalLeviIntegral originalLeviWeight leviVolume
  rw [integral_fintype_prod_eq_prod (μ:=fun l ↦ (volume:Measure (cartan (n l))))
    (fun l ↦originalWeight A B (α l) (β l) (d l)),block_factorization]
  change (∏l,originalBlock A B (α l) (β l) (d l))=_
  simp_rw [originalBlock_read (hn _) H,Finset.prod_mul_distrib]
  rfl

def originalVacuum (n : ι → ℕ) (A B : ℝ) (α β : ι → ℝ) : ℂ :=
  originalLeviIntegral A B α β (0:LeviCartan n)

theorem originalVacuum_read {n : ι → ℕ} (hn : ∀l,0<n l) {A B : ℝ} (H : 0<A+B)
    (α β : ι → ℝ) : originalVacuum n A B α β =
      centerSuppression n A B β * blockVacuum n (A+B) := by
  rw [originalVacuum,originalLevi_read hn H]
  simp [blockVacuum]

theorem marked_scale {n : ι → ℕ} (l : ι) (j : Fin (n l)) (a : ℝ) :
    a • markedSource l j 1 = markedSource l j a := by
  funext p
  by_cases K:p=l
  · subst p;simp [source_scale]
  · rw [Pi.smul_apply,marked_other K,marked_other K,smul_zero]

theorem marked_completed {n : ι → ℕ} (A B : ℝ) (α β : ι → ℝ) (l : ι) (j : Fin (n l)) :
    (∏p,∏i, completedScalar A B (α p) (β p) (markedSource l j 1 p i)) =
      completedScalar A B (α l) (β l) 1 := by
  rw [prod_eq_single l]
  · rw [marked_here,completed_mark]
  · intro p _ hp;simp [marked_other hp]
  · simp

theorem original_marked_read {n : ι → ℕ} (hn : ∀l,0<n l) {A B : ℝ} (H : 0<A+B)
    (α β : ι → ℝ) (l : ι) (j : Fin (n l)) :
    originalLeviIntegral A B α β (markedSource l j 1) =
      completedScalar A B (α l) (β l) 1 *
        (centerSuppression n A B β *
           blockIntegral (A+B) (markedSource l j (B/(A+B))) (markedSource l j (-A/(A+B)))) := by
  rw [originalLevi_read hn H,marked_completed,marked_scale,marked_scale]

def surfacePhase (A B α β : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (2*π*α)+Complex.ofReal (2*π*β*((B-A)/(A+B)))*Complex.I)

theorem completed_one {A B : ℝ} (H : A+B≠0) (α β : ℝ) :
    completedScalar A B α β 1 = (Real.exp ((A+B)*(B/(A+B))*(-A/(A+B))):ℂ) *
      surfacePhase A B α β := by
  unfold completedScalar surfacePhase
  rw [Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  simp only [one_pow,mul_one]
  have E : -(A*B/(A+B))+2*π*α=(A+B)*(B/(A+B))*(-A/(A+B))+2*π*α := by field_simp [H]
  rw [E,ofReal_add]
  ring

def originalMixed (n : ι → ℕ) (A B : ℝ) (α β : ι → ℝ) : ℂ :=
  (∫ x,∑ l,∑ j:Fin (n l),originalLeviWeight A B α β (markedSource l j 1) x ∂leviVolume n) /
    ((totalRank n:ℂ)*originalVacuum n A B α β)

theorem actual_levi_integral {n : ι → ℕ} (A B : ℝ) (α β : ι → ℝ) (d : LeviCartan n) :
    (∫x,originalLeviWeight A B α β d x ∂leviVolume n) = originalLeviIntegral A B α β d := rfl

theorem original_to_measured {n : ι → ℕ} (hn : ∀l,0<n l) {A B : ℝ} (H : 0<A+B) (α β : ι → ℝ) :
    originalMixed n A B α β =
      measured n (A+B) (B/(A+B)) (-A/(A+B)) (fun l ↦surfacePhase A B (α l) (β l)) := by
  unfold originalMixed
  rw [integral_finsetSum _ (fun l _ ↦integrable_finsetSum _ (fun j _ ↦originalLevi_i H α β (markedSource l j 1)))]
  simp_rw [integral_finsetSum _ (fun j _ ↦originalLevi_i H α β (markedSource _ j 1)),
    actual_levi_integral,original_marked_read hn H,completed_one H.ne']
  rw [originalVacuum_read hn H,measured,marked_actual H]
  have K : centerSuppression n A B β≠0:=suppression_ne_zero n A B β
  have E (l : ι) (j : Fin (n l)) :
      ((↑(Real.exp ((A+B)*(B/(A+B))*(-A/(A+B)))):ℂ) *
        surfacePhase A B (α l) (β l)) * (centerSuppression n A B β *
          blockIntegral (A+B) (markedSource l j (B/(A+B))) (markedSource l j (-A/(A+B)))) =
      centerSuppression n A B β * ((Real.exp ((A+B)*(B/(A+B))*(-A/(A+B))):ℂ) *
        (surfacePhase A B (α l) (β l) *
          blockIntegral (A+B) (markedSource l j (B/(A+B))) (markedSource l j (-A/(A+B))))) := by ring
  simp_rw [E,←mul_sum]
  rw [show (totalRank n:ℂ)*(centerSuppression n A B β*blockVacuum n (A+B))=
    centerSuppression n A B β*((totalRank n:ℂ)*blockVacuum n (A+B)) by ring,
    mul_div_mul_left _ _ K]

#print axioms originalLevi_i
#print axioms originalLevi_read
#print axioms original_to_measured
end AdS5CFT4.Localization.SurfaceWilson
