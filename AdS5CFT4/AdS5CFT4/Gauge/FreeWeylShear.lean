import AdS5CFT4.Gauge.FreeWeylJets
import AdS5CFT4.Gauge.AnomalyLedger
import AdS4CFT3.HopfClifford

/-! # Weyl stress correlator, verified Clifford trace, and the whole free multiplet

Four Euclidean γ directions use only the first two Fock slots from the
dimension-independent 4/3 Clifford construction. The two remaining slots
stay empty; the positive Weyl trace is explicitly over the empty and doubly
occupied states of those first two slots. No ABJM dynamics is imported.

Use the Gaussian Dirac/Weyl propagator with coefficient 1/(2π²), and the
symmetric bilinear T₁₂ = (barψ γ₁ ↔∂₂ ψ + barψ γ₂ ↔∂₁ ψ)/4. Distinct
insertions only, no coincident contact terms. -/
namespace AdS5CFT4.Gauge.FreeWeyl
noncomputable section
open AdS4CFT3.HopfClifford
open scoped BigOperators
open FreeVector

def fourAxis : Space → Axis := ![(0,false),(0,true),(1,false),(1,true)]
private theorem fourAxis_inj : Function.Injective fourAxis := by decide

def positiveStates : Fin 2 → State := ![∅,{0,1}]
/-- Two Clifford flips close on the two actual chiral basis states.
This provides the 2-component, rather than 4- or 16-component, trace. -/
theorem chirality_even_closed : ∀ (a b : Space) (s : Fin 2), ∃ j : Fin 2,
    toggle (fourAxis b).1 (toggle (fourAxis a).1 (positiveStates s)) = positiveStates j := by decide

def ket (s : State) : Spinor := fun u => if u=s then 1 else 0
def spinTrace4 (a b c d : Space) : ℝ :=
  (∑ s : Fin 2, gamma (fourAxis a) (gamma (fourAxis b)
    (gamma (fourAxis c) (gamma (fourAxis d) (ket (positiveStates s))))) (positiveStates s)).re

private theorem tr_abba (a b : Space) : spinTrace4 a b b a = 2 := by
  simp [spinTrace4,gamma_square,ket]
private theorem tr_aabb (a b : Space) : spinTrace4 a a b b = 2 := by
  simp [spinTrace4,gamma_square,ket]
private theorem tr_abab (a b : Space) (hab : a ≠ b) : spinTrace4 a b a b = -2 := by
  have h (v : Spinor) : gamma (fourAxis a) (gamma (fourAxis b)
    (gamma (fourAxis a) (gamma (fourAxis b) v))) = -v := by
    rw [gamma_anticommute (fourAxis b) (fourAxis a) (fun e => hab (fourAxis_inj e.symm)),
      map_neg,gamma_square,gamma_square]
  simp [spinTrace4,h,ket]

/-- Signed connected trace of two split fermion bilinears. The two
bidirectional derivatives differentiate either propagator in the loop. -/
def fermionLoop (c t : ℝ) (m n p q : Space) :=
  -(∑ a : Space, ∑ b : Space, spinTrace4 m a p b * (
      part q (part n (kernel c a)) (axis t) * kernel c b (axis (-t)) +
      part n (kernel c a) (axis t) * part q (kernel c b) (axis (-t)) +
      part q (kernel c a) (axis t) * part n (kernel c b) (axis (-t)) +
      kernel c a (axis t) * part q (part n (kernel c b)) (axis (-t))))

def weylShear (c t : ℝ) := (fermionLoop c t 1 2 1 2 + fermionLoop c t 2 1 2 1 +
    fermionLoop c t 1 2 2 1 + fermionLoop c t 2 1 1 2)/16

theorem weyl_shear_value (c t : ℝ) (ht : t ≠ 0) : weylShear c t = 2*c^2/t^8 := by
  have n1 : (1:Space) ≠ 0 := by decide
  have n2 : (2:Space) ≠ 0 := by decide
  have n12 : (1:Space) ≠ 2 := by decide
  have hmt : -t ≠ 0 := neg_ne_zero.mpr ht
  simp only [weylShear,fermionLoop,axis_second c t ht _ _ _ n1 n1,axis_second c t ht _ _ _ n2 n2,
    axis_second c t ht _ _ _ n1 n2,axis_second c t ht _ _ _ n2 n1,
    axis_second c (-t) hmt _ _ _ n1 n1,axis_second c (-t) hmt _ _ _ n2 n2,
    axis_second c (-t) hmt _ _ _ n1 n2,axis_second c (-t) hmt _ _ _ n2 n1,
    axis_first c t ht _ _ n1,axis_first c t ht _ _ n2,axis_first c (-t) hmt _ _ n1,
    axis_first c (-t) hmt _ _ n2,axis_value c t ht,axis_value c (-t) hmt,Fin.sum_univ_four]
  norm_num [delta,tr_abba,tr_aabb,tr_abab _ _ n1,tr_abab _ _ n2,tr_abab _ _ n12,
    tr_abab _ _ (Ne.symm n12)]
  <;> ring

theorem weyl_CT (t : ℝ) (ht : t ≠ 0) :
    2*t^8*weylShear (1/(2*Real.pi^2)) t = 1/Real.pi^4 := by
  rw [weyl_shear_value _ _ ht]
  field_simp [ht,Real.pi_ne_zero]
  <;> ring

def freeMultipletShear (d : ℕ) (t : ℝ) := (d:ℝ) *
  (6*FreeScalar.scalarShear (1/(4*Real.pi^2)) t + 4*weylShear (1/(2*Real.pi^2)) t +
    vectorShear (1/(4*Real.pi^2)) t)

/-- Full free multiplet, independent from component heat-kernel anomaly weights.
The fundamental traceless colour-space dimension comes from rank–nullity. -/
theorem su_free_CT (N : ℕ) (hN : 0<N) (t : ℝ) (ht : t ≠ 0) :
    2*t^8*freeMultipletShear (Anomaly.adjointDim N) t = 10*((N:ℝ)^2-1)/Real.pi^4 := by
  have n : (Anomaly.adjointDim N : ℝ)+1=(N:ℝ)^2 := by exact_mod_cast Anomaly.actual_adjoint_rank N hN
  rw [freeMultipletShear,FreeScalar.shear_at_separation _ _ ht,weyl_shear_value _ _ ht,
    vector_shear_value _ _ ht]
  field_simp [ht,Real.pi_ne_zero]
  <;> nlinarith

#print axioms weyl_CT
#print axioms su_free_CT
end
end AdS5CFT4.Gauge.FreeWeyl
