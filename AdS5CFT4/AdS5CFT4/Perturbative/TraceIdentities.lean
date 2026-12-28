import AdS5CFT4.Perturbative.BMNTopology
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Full one-loop D₂ respects every actual finite-N traceless identity

The antecedent is equality of functions on *all actual pairs of complex
traceless matrices*, not membership of a postulated list of trace relations.
Projecting the polynomial coordinates onto the traceless slice and polynomial
extensionality identify its full vanishing ideal with (Tr X,Tr Z). This
includes finite-rank multitrace/Cayley–Hamilton identities of every degree. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TraceIdentities
open Matrix MvPolynomial
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
abbrev A (ι : Type*) := Pol ι ℂ

def projectCoord (c : Coord ι) : A ι :=
  projectedLetter (1/(Fintype.card ι : ℂ)) c.1 c.2.1 c.2.2

def project : A ι →+* A ι := MvPolynomial.eval₂Hom MvPolynomial.C projectCoord

def physicalMatrix (x : Coord ι → ℂ) (f : Bool) : Mat ι ℂ :=
  (projectedLetter (1/(Fintype.card ι : ℂ)) f : Mat ι (A ι)).map (MvPolynomial.eval x)

theorem physical_traceless (x : Coord ι → ℂ) (f : Bool) : (physicalMatrix x f).trace=0 := by
  rw [physicalMatrix,←AddMonoidHom.map_trace,traceless_fields,map_zero]

theorem eval_projection (x : Coord ι → ℂ) (p : A ι) : MvPolynomial.eval x (project p) =
    readAt (physicalMatrix x false) (physicalMatrix x true) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [project,readAt]
  | add p q h g => simp [h,g]
  | mul_X p i h =>
    rw [map_mul,map_mul,map_mul,h]
    congr 1
    obtain ⟨f,i,j⟩ := i
    cases f <;> simp [readAt,project,projectCoord,physicalMatrix]

abbrev quotient (ι : Type*) [Fintype ι] [DecidableEq ι] : A ι →+* (A ι ⧸ (traceIdeal : Ideal (A ι))) :=
  Ideal.Quotient.mk _

theorem killed_flavor (f : Bool) : quotient ι (letter f : Mat ι (A ι)).trace=0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [show (letter f : Mat ι (A ι)).trace = obs [f] by simp [obs,word]]
  apply Ideal.subset_span
  cases f <;> simp

theorem same_variable (c : Coord ι) : quotient ι (projectCoord c) = quotient ι (MvPolynomial.X c) := by
  obtain ⟨f,i,j⟩ := c
  by_cases h : i=j <;>
    simp [projectCoord,projectedLetter,Matrix.scalar_apply,Matrix.diagonal_apply,h,killed_flavor,letter]

theorem same_projected (p : A ι) : quotient ι (project p)=quotient ι p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [project]
  | add p q h g => simp [h,g]
  | mul_X p i h =>
    simp only [map_mul,h]
    rw [show project (X i : A ι)=projectCoord i by simp [project],same_variable]

def agree (p q : A ι) := ∀ X Z : Mat ι ℂ, X.trace=0 → Z.trace=0 → readAt X Z p=readAt X Z q

theorem agree_iff (p q : A ι) : agree p q ↔ quotient ι p=quotient ι q := by
  constructor
  · intro h
    have e : project p=project q := MvPolynomial.funext (fun x => by
      rw [eval_projection,eval_projection]
      exact h _ _ (physical_traceless ..) (physical_traceless ..))
    exact (same_projected p).symm.trans ((congrArg (quotient ι) e).trans (same_projected q))
  · intro e X Z hX hZ
    obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp (Ideal.Quotient.eq.mp e)
    have H := congrArg (readAt X Z) h
    simp [obs_at,valueWord,hX,hZ] at H
    linear_combination -H

/-- Any exact finite-rank identity, including equalities expressed in arbitrarily
many traces, remains true after the actual full normal-ordered one-loop operator. -/
theorem D2_respects_every_relation (p q : A ι) (h : agree p q) : agree (oneLoop p) (oneLoop q) :=
  (agree_iff ..).mpr (quotient_congr p q ((agree_iff ..).mp h))

end AdS5CFT4.Perturbative.TraceIdentities
#print axioms AdS5CFT4.Perturbative.TraceIdentities.agree_iff
#print axioms AdS5CFT4.Perturbative.TraceIdentities.D2_respects_every_relation
