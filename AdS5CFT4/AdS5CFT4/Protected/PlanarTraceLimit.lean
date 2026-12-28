import AdS5CFT4.Protected.ColorLoops
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Emergent planar Fock metric for fixed finite charge
Divide a pair of degree-J trace permutations by N^J, then take the *actual*
large-N limit. A matching survives precisely if it conjugates the two trace
permutations, and a diagonal norm tends to the product of trace lengths and
equal-length multiplicity factorials. This is not a limit uniform in charge. -/
noncomputable section
namespace AdS5CFT4.Protected.Planar
open Filter Finset
open scoped Topology Classical
open ColorLoops
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalTrace)
variable {n : ℕ}

theorem cycles_le (p : TraceType n) : cycles p ≤ n := by
  simpa [cycles] using (Fintype.card_le_of_surjective
    (Quotient.mk (Equiv.Perm.SameCycle.setoid p)) (Quotient.mk_surjective))

theorem maximal_loops (p : TraceType n) : cycles p = n ↔ p = 1 := by
  let q := Quotient.mk (Equiv.Perm.SameCycle.setoid p)
  have hs : Function.Surjective q := Quotient.mk_surjective
  constructor
  · intro h
    have hcard : Fintype.card (Fin n) = Fintype.card (Orbits p) := by simpa [cycles] using h.symm
    have hi := (Finite.injective_iff_surjective_of_equiv
        (Fintype.equivOfCardEq hcard) (f:=q)).mpr hs
    apply Equiv.ext
    intro i
    apply hi
    apply Quotient.sound
    change p.SameCycle (p i) i
    simp
    exact Equiv.Perm.SameCycle.rfl
  · rintro rfl
    have hi : Function.Injective q := by
      intro i j h
      have h₁ : (1:TraceType n).SameCycle i j := Quotient.exact h
      simpa using h₁
    have hCard := Fintype.card_congr (Equiv.ofBijective q ⟨hi,hs⟩)
    simpa [cycles] using hCard.symm

theorem loop_one (s t p : TraceType n) : loopPerm s t p = 1 ↔ t * p = p * s := by
  rw [loopPerm, mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul]

def leadingCount (s t : TraceType n) : ℕ :=
  Fintype.card {p : TraceType n // t * p = p * s}

private theorem pow_limit (c d : ℕ) (h : c ≤ d) :
    Tendsto (fun N : ℕ => (N:ℂ)^c/(N:ℂ)^d) atTop (𝓝 (if c=d then 1 else 0)) := by
  by_cases he : c=d
  · subst d
    rw [if_pos rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    symm
    exact div_self (pow_ne_zero _ (by exact_mod_cast (show N ≠ 0 by omega)))
  · rw [if_neg he]
    have hk : d-c ≠ 0 := by omega
    have step := (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℂ)).pow (d-c)
    apply (show Tendsto (fun N : ℕ => ((N:ℂ)⁻¹)^(d-c)) atTop (𝓝 0) by simpa [hk] using step).congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hz : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [inv_pow, eq_div_iff (pow_ne_zero _ hz), show d = d-c+c by omega] 
    simp [Nat.add_sub_cancel, pow_add, ←mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz)]

theorem normalized_pair (s t : TraceType n) :
    Tendsto (fun N : ℕ => Gaussian.inner (literalTrace (N:=N) s) (literalTrace t) / (N:ℂ)^n)
      atTop (𝓝 (leadingCount s t:ℂ)) := by
  have l := tendsto_finsetSum (univ : Finset (TraceType n))
      (fun p _ => pow_limit (cycles (loopPerm s t p)) n (cycles_le _))
  simpa [actual_loop_gram, Finset.sum_div, maximal_loops, loop_one,
    leadingCount, Fintype.card_subtype] using l

theorem leading_off_class (s t : TraceType n) (h : s.cycleType ≠ t.cycleType) :
    leadingCount s t = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun ⟨p,hp⟩ => h (Equiv.Perm.isConj_iff_cycleType_eq.mp ?_)⟩
  exact isConj_iff.mpr ⟨p, (mul_inv_eq_iff_eq_mul.mpr hp.symm)⟩

/-- Centralizer factor z_λ, with the separate factorial of the number of singleton
cycles because mathlib's cycleType omits fixed points. -/
theorem leading_self (s : TraceType n) :
    leadingCount s s = (n-s.cycleType.sum).factorial*s.cycleType.prod *
      ∏ j ∈ s.cycleType.toFinset, (s.cycleType.count j).factorial := by
  let e : {p : TraceType n // s*p=p*s} ≃ Subgroup.centralizer ({s}:Set (TraceType n)) :=
    Equiv.subtypeEquivRight (fun p => by
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact eq_comm)
  unfold leadingCount
  rw [Fintype.card_congr e, ←Nat.card_eq_fintype_card, Equiv.Perm.nat_card_centralizer]
  simp

end AdS5CFT4.Protected.Planar
#print axioms AdS5CFT4.Protected.Planar.normalized_pair
#print axioms AdS5CFT4.Protected.Planar.leading_off_class
#print axioms AdS5CFT4.Protected.Planar.leading_self
