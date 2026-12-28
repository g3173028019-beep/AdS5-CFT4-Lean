import AdS5CFT4.Perturbative.QSCSampledRatioLimit
import Mathlib.Topology.Sequences

/-! Compact parameter closure of the actual increasing
collocation scheme. The original notebook's summed
relative squared residual controls all samples. A
nonzero denominator anchor at the limit prevents a
diverging fitted constant from invalidating passage
to the exact numerator equation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Filter Set
open scoped Topology

variable {X:Type*} [PseudoMetricSpace X] [CompactSpace X]

theorem compact_sampled_fit(F B:X×ℝ→ℂ)(FC:Continuous F)(BC:Continuous B)
    (B0:∀p:X,∃s∈Icc (-1:ℝ) 1,B (p,s)≠0)
    (x:ℕ→X)(v w err:∀n:ℕ,Fin (n+1)→ℂ)(α:ℕ→ℂ)
    (ε:ℕ→ℝ)(T:Tendsto ε atTop (𝓝 0))
    (FV:∀n i,‖v n i-F (x n,cutNode n i)‖≤ε n)
    (BW:∀n i,‖w n i-B (x n,cutNode n i)‖≤ε n)
    (RE:∀n i,‖err n i‖≤ε n)
    (Fit:∀n i,v n i=α n*w n i*(1+err n i)):
    ∃p:X,∃a:ℂ,∀s∈Icc (-1:ℝ) 1,F (p,s)=a*B (p,s):=by
  obtain ⟨p,_,φ,M,L⟩:=isCompact_univ.isSeqCompact (fun n=>mem_univ (x n))
  obtain ⟨a,_,H⟩:=actual_sampled_ratio_limit F B FC BC (x ∘ φ) p L φ M.tendsto_atTop (B0 p)
    (fun n=>v (φ n)) (fun n=>w (φ n)) (fun n=>err (φ n)) (α ∘ φ) (ε ∘ φ) (T.comp M.tendsto_atTop)
    (fun n i=>FV (φ n) i) (fun n i=>BW (φ n) i) (fun n i=>RE (φ n) i) (fun n i=>Fit (φ n) i)
  exact ⟨p,a,H⟩

def authorRatioError(v w a:ℂ):ℂ:=v/w/a-1

def authorRatioCost {n:ℕ}(v w:Fin (n+1)→ℂ)(a:ℂ):ℝ:=
  ∑j:Fin (n+1),‖authorRatioError (v j) (w j) a‖^2

theorem ratio_error_eq(v w a:ℂ)(W:w≠0)(A:a≠0):
    v=a*w*(1+authorRatioError v w a):=by
  unfold authorRatioError
  field_simp
  ring

theorem ratio_cost_bound {n:ℕ}(v w:Fin (n+1)→ℂ)(a:ℂ)(i:Fin (n+1)):
    ‖authorRatioError (v i) (w i) a‖≤Real.sqrt (authorRatioCost v w a):=by
  calc
    _=Real.sqrt (‖authorRatioError (v i) (w i) a‖^2):=(Real.sqrt_sq (norm_nonneg _)).symm
    _≤_:=Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _=>sq_nonneg ‖authorRatioError (v j) (w j) a‖) (Finset.mem_univ i))

theorem compact_sampled_author_ratio(F B:X×ℝ→ℂ)(FC:Continuous F)(BC:Continuous B)
    (B0:∀p:X,∃s∈Icc (-1:ℝ) 1,B (p,s)≠0)
    (x:ℕ→X)(v w:∀n:ℕ,Fin (n+1)→ℂ)(α:ℕ→ℂ)
    (V0:∀n,α n≠0)(W0:∀n i,w n i≠0)
    (δ:ℕ→ℝ)(T:Tendsto δ atTop (𝓝 0))
    (FV:∀n i,‖v n i-F (x n,cutNode n i)‖≤δ n)
    (BW:∀n i,‖w n i-B (x n,cutNode n i)‖≤δ n)
    (Cost:Tendsto (fun n=>authorRatioCost (v n) (w n) (α n)) atTop (𝓝 0)):
    ∃p:X,∃a:ℂ,∀s∈Icc (-1:ℝ) 1,F (p,s)=a*B (p,s):=by
  let ε:ℕ→ℝ:=fun n=>max (δ n) (Real.sqrt (authorRatioCost (v n) (w n) (α n)))
  have S:Tendsto (fun n=>Real.sqrt (authorRatioCost (v n) (w n) (α n))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp Cost
  have E:Tendsto ε atTop (𝓝 0):=by
    simpa only [max_self] using T.max S
  exact compact_sampled_fit F B FC BC B0 x v w (fun n i=>authorRatioError (v n i) (w n i) (α n)) α ε E
    (fun n i=>(FV n i).trans (le_max_left _ _)) (fun n i=>(BW n i).trans (le_max_left _ _))
    (fun n i=>(ratio_cost_bound (v n) (w n) (α n) i).trans (le_max_right _ _))
    (fun n i=>ratio_error_eq _ _ _ (W0 n i) (V0 n))

#print axioms compact_sampled_fit
#print axioms compact_sampled_author_ratio
end AdS5CFT4.Perturbative.QSC.MixedQ
