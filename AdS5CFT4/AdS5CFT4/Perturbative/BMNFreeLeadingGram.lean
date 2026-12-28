import AdS5CFT4.Perturbative.BMNFreePlanarCut
import AdS5CFT4.Protected.FlavorSewnTrace

/-! Actual three-flavor free Gaussian finite-color Wick
polynomial for arbitrary parent and daughter trace wirings.
For a single-to-double trace pairing there is no leading
same-wiring N^n term; the N^{n-1} coefficient counts exactly
flavor-preserving single-link transposition cuts of the true
double-line color graph. This is independent of the one-loop
dilatation Hamiltonian and its nonplanar splitting. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Finset Filter
open AdS5CFT4.Protected ColorLoops FlavorWick Planar
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring edgeWord)
open scoped Classical Topology

variable {κ:Type*}[Fintype κ] {n N:ℕ}
theorem actual_flavor_loop_gram(f g:Fin n→κ)(s t:TraceType n):
    Gaussian.inner (flavoredTrace (N:=N) g s) (flavoredTrace f t)=
      ∑p:TraceType n,if f∘p=g then (N:ℂ)^(cycles (loopPerm s t p)) else 0:=by
  rw [actual_flavored_pair]
  unfold sew
  simp_rw [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,colored_match]
  conv_lhs =>
    enter [2,u]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases H:f∘p=g
  · simp only [H,true_and,if_true]
    exact_mod_cast (single_match_sum N s t p)
  · simp [H]

def cutCount(f g:Fin n→κ)(s t:TraceType n):ℕ:=
  ∑p:TraceType n,if f∘p=g ∧ (loopPerm s t p).IsSwap then 1 else 0

theorem no_equal_wiring {s t:TraceType n}(D:s.cycleType≠t.cycleType)(p:TraceType n):
    loopPerm s t p≠1:=by
  intro E
  have H: t*p=p*s:=(loop_one s t p).mp E
  exact D (Equiv.Perm.isConj_iff_cycleType_eq.mp
    (isConj_iff.mpr ⟨p,(mul_inv_eq_iff_eq_mul.mpr H.symm)⟩))

theorem one_less_bound {s t:TraceType n}(D:s.cycleType≠t.cycleType)(p:TraceType n):
    cycles (loopPerm s t p)+1≤n:=by
  have H:=cycles_le (loopPerm s t p)
  have K:cycles (loopPerm s t p)≠n:=fun E=>no_equal_wiring D p ((maximal_loops _).mp E)
  omega

private theorem monomial_limit(c d:ℕ)(H:c ≤ d):
    Tendsto (fun N:ℕ=>(N:ℂ)^c/(N:ℂ)^d) atTop (𝓝 (if c=d then 1 else 0)):=by
  by_cases E:c=d
  · subst d
    rw [if_pos rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N P
    exact (div_self (pow_ne_zero _ (by exact_mod_cast (show N≠0 by omega)))).symm
  · rw [if_neg E]
    have S:d-c≠0:=by omega
    have L:Tendsto (fun N:ℕ=>((N:ℂ)⁻¹)^(d-c)) atTop (𝓝 0):=by
      simpa [S] using (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℂ)).pow (d-c)
    apply L.congr'
    filter_upwards [eventually_ge_atTop 1] with N P
    have Z:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
    rw [inv_pow,eq_div_iff (pow_ne_zero _ Z),show d=d-c+c by omega]
    simp [Nat.add_sub_cancel,pow_add,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ Z)]

theorem actual_split_leading(f g:Fin n→κ)(s t:TraceType n)(D:s.cycleType≠t.cycleType):
    Tendsto (fun N:ℕ=>Gaussian.inner (flavoredTrace (N:=N) g s) (flavoredTrace f t)/(N:ℂ)^(n-1))
      atTop (𝓝 (cutCount f g s t:ℂ)):=by
  have E(p:TraceType n):Tendsto
      (fun N:ℕ=>(if f∘p=g then (N:ℂ)^(cycles (loopPerm s t p)) else 0)/(N:ℂ)^(n-1))
      atTop (𝓝 (if f∘p=g ∧ (loopPerm s t p).IsSwap then 1 else 0)):=by
    by_cases F:f∘p=g
    · simp only [F,if_true,true_and]
      have H:=one_less_bound D p
      have C:cycles (loopPerm s t p)=n-1↔(loopPerm s t p).IsSwap:=by
        rw [←one_cut_iff];omega
      rw [←C]
      have L:=monomial_limit (cycles (loopPerm s t p)) (n-1) (by omega)
      by_cases R:cycles (loopPerm s t p)=n-1
      · simpa only [if_pos R] using L
      · simpa only [if_neg R] using L
    · simp [F,tendsto_const_nhds]
  have H:=tendsto_finsetSum (univ:Finset (TraceType n)) (fun p _=>E p)
  simp_rw [actual_flavor_loop_gram,Finset.sum_div]
  simpa [cutCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using H

#print axioms actual_flavor_loop_gram
#print axioms actual_split_leading
end AdS5CFT4.Perturbative.BMNFreeSplit
