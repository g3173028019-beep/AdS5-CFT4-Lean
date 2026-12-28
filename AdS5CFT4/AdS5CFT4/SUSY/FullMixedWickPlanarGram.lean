import AdS5CFT4.SUSY.FullMixedWickColorLoops
import Mathlib.Analysis.SpecificLimits.Normed

/-! Fixed-length large-rank limit of the true graded uncentered
Gram. Only actual labeled graph conjugacies survive the leading
power, with their genuine signed Wick coefficient, not unsigned
centralizer size for a fermionic trace. The small cycle-count
and power-limit mathematics reuses the earlier independent
Protected.PlanarTraceLimit argument, whose cold dependency
chain is not rebuilt. No uniform growing-length claim. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators Filter
open scoped Classical Topology

lemma wick_cycles_le {n:ℕ}(p:TracePerm n):loopCount p≤n:=by
  simpa [loopCount] using (Fintype.card_le_of_surjective
    (Quotient.mk (Equiv.Perm.SameCycle.setoid p)) (Quotient.mk_surjective))

lemma wick_max_cycles {n:ℕ}(p:TracePerm n):loopCount p=n ↔ p=1:=by
  let q:=Quotient.mk (Equiv.Perm.SameCycle.setoid p)
  have hs:Function.Surjective q:=Quotient.mk_surjective
  constructor
  · intro h
    have C:Fintype.card (Fin n)=Fintype.card (LoopOrbits p):=by simpa [loopCount] using h.symm
    have I:=(Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq C) (f:=q)).mpr hs
    apply Equiv.ext
    intro i
    apply I
    exact Quotient.sound (show p.SameCycle (p i) i by simp;exact Equiv.Perm.SameCycle.rfl)
  · rintro rfl
    have I:Function.Injective q:=by
      intro i j h
      have H:(1:TracePerm n).SameCycle i j:=Quotient.exact h
      simpa using H
    have C:=Fintype.card_congr (Equiv.ofBijective q ⟨I,hs⟩)
    simpa [loopCount] using C.symm

lemma wick_loop_one {n:ℕ}(s t p:TracePerm n):wickLoop s t p=1 ↔ t*p=p*s:=by
  rw [wickLoop,mul_inv_eq_one,mul_assoc,inv_mul_eq_iff_eq_mul]

lemma wick_pow_limit (c d:ℕ)(H:c≤d):
    Tendsto (fun N:ℕ=>(N:ℂ)^c/(N:ℂ)^d) atTop (𝓝 (if c=d then 1 else 0)):=by
  by_cases E:c=d
  · subst d
    rw [if_pos rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    symm
    exact div_self (pow_ne_zero _ (by exact_mod_cast (show N≠0 by omega)))
  · rw [if_neg E]
    have ne:d-c≠0:=by omega
    have J:=(tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℂ)).pow (d-c)
    apply (show Tendsto (fun N:ℕ=>((N:ℂ)⁻¹)^(d-c)) atTop (𝓝 0) by simpa [ne] using J).congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have Z:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
    rw [inv_pow,eq_div_iff (pow_ne_zero _ Z),show d=d-c+c by omega]
    simp [Nat.add_sub_cancel,pow_add,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ Z)]

def leadingGram {K L n:ℕ}(a b:Fin n→Label K L)(s t:TracePerm n):ℂ:=
  ∑p:TracePerm n,if b∘p=a ∧ t*p=p*s then routeWeight n a b p else 0

theorem actual_signed_planar_limit {K L n:ℕ}(a b:Fin n→Label K L)(s t:TracePerm n):
    Tendsto (fun N:ℕ=>gram (permTrace (N:=N) a s) (permTrace b t)/(N:ℂ)^n)
      atTop (𝓝 (leadingGram a b s t)):=by
  simp_rw [actual_graded_trace_gram,Finset.sum_div,mul_div_assoc]
  unfold leadingGram
  apply tendsto_finsetSum
  intro p _
  by_cases H:b∘p=a
  · simp only [H,true_and,if_true]
    have T:=tendsto_const_nhds (x:=routeWeight n a b p) |>.mul
      (wick_pow_limit (loopCount (wickLoop s t p)) n (wick_cycles_le _))
    simp only [wick_max_cycles,wick_loop_one] at T
    split_ifs at T ⊢ <;>simpa using T
  · simp [H,tendsto_const_nhds]

theorem off_orbit_zero {K L n:ℕ}(a b:Fin n→Label K L)(s t:TracePerm n)
    (H:¬∃p:TracePerm n,b∘p=a ∧ t*p=p*s):leadingGram a b s t=0:=by
  unfold leadingGram
  apply sum_eq_zero
  intro p _
  exact if_neg (fun C=>H ⟨p,C⟩)

#print axioms actual_signed_planar_limit
#print axioms off_orbit_zero
end AdS5CFT4.SUSY.FullMixed
