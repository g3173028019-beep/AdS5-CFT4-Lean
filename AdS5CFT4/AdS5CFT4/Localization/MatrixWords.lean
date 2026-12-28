import AdS5CFT4.Localization.MatrixLoop
/-! # An exact finite-colour evaluator for every Gaussian multi-trace word
The auxiliary recursion fuel is accompanied by a theorem that it is sufficient;
there is no interpolation in N and no large-N approximation. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.MatrixWords
open MatrixLoop

def cost (L : List ℕ) := 2*L.sum+L.length
def calcMoment (n : ℝ) : ℕ→List ℕ→ℝ
  | _,[] => 1
  | 0,_::_ => 0
  | f+1,0::ls => n*calcMoment n f ls
  | f+1,(k+1)::ls => (∑ l∈range k,calcMoment n f (l::(k-1-l)::ls))+
       ((merges k [] ls).map (fun t ↦(t.1 : ℝ)*calcMoment n f t.2)).sum

theorem merge_size (k : ℕ) (pre ds : List ℕ) (t : ℕ×List ℕ) (h : t∈merges k pre ds) :
    t.2.sum ≤ k+pre.sum+ds.sum ∧ t.2.length=pre.length+ds.length := by
  induction ds generalizing pre with
  | nil => simp [merges] at h
  | cons d ds ih =>
    simp only [merges,List.mem_cons] at h
    rcases h with rfl|h
    · simp only [List.sum_cons,List.sum_append,List.length_cons,List.length_append];constructor <;> omega
    · have H := ih (d::pre) h
      simp only [List.sum_cons,List.length_cons] at H ⊢;constructor <;> omega

theorem correct (N f : ℕ) (ls : List ℕ) (budget : cost ls ≤ f) :
    moment N ls=calcMoment (N:ℝ) f ls := by
  induction f generalizing ls with
  | zero =>
    cases ls with
    | nil => exact moment_nil N
    | cons d ds => simp [cost] at budget
  | succ f ih =>
    cases ls with
    | nil => exact moment_nil N
    | cons d ds =>
      cases d with
      | zero =>
        rw [moment_zero,calcMoment,ih ds (by simp [cost] at budget ⊢;omega)]
      | succ k =>
        rw [word_loop,calcMoment]
        congr 1
        · apply sum_congr rfl;intro l hl
          apply ih
          have z := mem_range.mp hl
          simp only [cost,List.sum_cons,List.length_cons] at budget ⊢;omega
        · apply congrArg List.sum;apply List.map_congr_left;intro t ht
          have B : cost t.2 ≤ f := by
            have H := merge_size k [] ds t ht
            simp only [cost,List.sum_cons,List.length_cons,List.sum_nil,List.length_nil,zero_add,add_zero] at H budget ⊢
            omega
          rw [ih t.2 B]

/-- Exact answer, a finite polynomial evaluation in the matrix rank. -/
theorem computed (N : ℕ) (ls : List ℕ) : moment N ls=calcMoment N (cost ls) ls := correct N _ ls le_rfl
#print axioms computed
end AdS5CFT4.Localization.MatrixWords
