import AdS5CFT4.Perturbative.SL2CoherentLimit
import AdS5CFT4.Perturbative.SL2CircularLimit
/-! # Actual periodic occupation phases of the noncompact helix

Move from a normalized pair at relative phase q to the literal phases
q^j,q^(j+1) at adjacent sites. Every harmonic hop preserves total
derivative number, so the common phase cancels in the positive edge
form. This remains true at the seam q^J=1. The mean charge lattice is
not projected to a fixed total integer spin.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2Coherent
open Complex Finset Filter

def pairAmp (t : ℝ) (p q : ℂ) (a b : ℕ) : ℂ :=
  (1-(t:ℂ))*(Real.sqrt t:ℂ)^(a+b)*p^a*q^b

def phaseEdge (t : ℝ) (p q : ℂ) (a b d : ℕ) : ℝ :=
  normSq (pairAmp t p q (a+d+1) b-pairAmp t p q a (b+d+1))/(d+1)

def actualBond (t : ℝ) (p q : ℂ) : ℝ :=
  ∑' s : ℕ×ℕ×ℕ,phaseEdge t p q s.1 s.2.1 s.2.2

theorem common_phase (t : ℝ) (p q : ℂ) (a b : ℕ) :
    pairAmp t p (p*q) a b=p^(a+b)*amp t q a b := by
  unfold pairAmp amp
  rw [mul_pow,pow_add]
  ring

theorem actual_phase_edge (t : ℝ) (p q : ℂ) (hp : normSq p=1) (a b d : ℕ) :
    phaseEdge t p (p*q) a b d=edge t q a b d := by
  have E : normSq (p^(a+b+d+1))=1 := by
    have hn : ‖p‖=1 := by rw [normSq_eq_norm_sq] at hp;nlinarith [norm_nonneg p]
    rw [normSq_eq_norm_sq,norm_pow,hn,one_pow,one_pow]
  unfold phaseEdge edge
  rw [common_phase,common_phase,show a+d+1+b=a+b+d+1 by omega,
    show a+(b+d+1)=a+b+d+1 by omega,←mul_sub,normSq_mul,E,one_mul]

theorem adjacent_bond (t : ℝ) (q : ℂ) (hq : normSq q=1) (j : ℕ) :
    actualBond t (q^j) (q^(j+1))=bondForm t q := by
  have hp : normSq (q^j)=1 := by
    have hn : ‖q‖=1 := by rw [normSq_eq_norm_sq] at hq;nlinarith [norm_nonneg q]
    rw [normSq_eq_norm_sq,norm_pow,hn,one_pow,one_pow]
  unfold actualBond bondForm
  rw [pow_succ]
  simp_rw [actual_phase_edge t (q^j) q hp]

/-- Actual periodic sum, with the seam's final phase evaluated at site 0. -/
def periodicForm (n : ℕ) (u : ℝ) (k : ℤ) : ℝ :=
  ((n:ℝ)+1)/(8*Real.pi^2)*∑ j∈range (n+1),
    actualBond (u/(1+u)) ((phase (pitch n k))^j)
      (if j=n then 1 else (phase (pitch n k))^(j+1))

theorem actual_periodic_eq (n : ℕ) (u : ℝ) (k : ℤ) : periodicForm n u k=scaledGauge n u k := by
  unfold periodicForm scaledGauge
  apply congrArg (fun z : ℝ=>((n:ℝ)+1)/(8*Real.pi^2)*z)
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j=n
  · subst j
    rw [if_pos rfl]
    calc
      _ = actualBond (u/(1+u)) ((phase (pitch n k))^n) ((phase (pitch n k))^(n+1)) :=
          congrArg (actualBond (u/(1+u)) ((phase (pitch n k))^n)) (phase_period n k).symm
      _ = _ := adjacent_bond _ _ (phase_sq _) n
  · rw [if_neg h,adjacent_bond _ _ (phase_sq _)]

/-- Independent leading long-charge coefficients of the true circular
branch and the actual normalized planar noncompact coherent chain.
The matching is at fixed mean spin density u, not an exact eigenstate
identification. The usual T²=λ and J=L are physical identification inputs. -/
theorem actual_two_sides (T u : ℝ) (k m : ℤ) (hT : 0<T) (hu : 0≤u)
    (hm : (k:ℝ)*u+(m:ℝ)=0) : 
    ∃ x : ℕ→ℝ, (∀ n,1≤x n ∧ x n≤1+SL2Circular.excessBound u k m (SL2Circular.largeW n) ∧
      SL2Circular.radialEq u k m (SL2Circular.largeW n) (x n)=0) ∧
    Filter.Tendsto (fun n=>periodicForm n u k) Filter.atTop (nhds (u*(1+u)*(k:ℝ)^2/2)) ∧
    Filter.Tendsto (fun n=>SL2Circular.charge T (SL2Circular.largeW n)*
      (SL2Circular.energy T (SL2Circular.radius u (x n))
         (SL2Circular.freq u k m (SL2Circular.largeW n) (x n))-
      SL2Circular.spin T (SL2Circular.radius u (x n)) (SL2Circular.largeW n*x n)-
      SL2Circular.charge T (SL2Circular.largeW n))/T^2) Filter.atTop (nhds (u*(1+u)*(k:ℝ)^2/2)) := by
  obtain ⟨x,h⟩:=SL2Circular.branch_family u k m hu
  refine ⟨x,h,?_,?_⟩
  · simp_rw [actual_periodic_eq]
    exact actual_gauge_limit u hu k
  · convert SL2Circular.true_circular_limit T u k m hT hu hm x h using 1
    ring

#print axioms actual_phase_edge
#print axioms actual_periodic_eq
#print axioms actual_two_sides
end AdS5CFT4.Perturbative.SL2Coherent
