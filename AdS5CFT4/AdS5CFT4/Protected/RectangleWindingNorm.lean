import AdS5CFT4.Protected.RectangleWindingSlater
/-! Actual N-particle complex Gaussian measure for a rectangular
filled sea: every distinct allowed winding transition gives a
distinct occupation set and its true Hermitian cross Gram vanishes.
The sum is not an independent-particle probabilistic guess. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangleWinding
open Matrix Finset MeasureTheory
open AdS5CFT4.Moduli.LLM.Ginibre
open AdS5CFT4.Protected.Gaussian (ensemble)
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (bare_overlap)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def seaMetric(N K:ℕ):ℂ:=(N.factorial:ℂ)*∏i:Fin N,((K+i.val).factorial:ℂ)
def rising(n q:ℕ):ℂ:=((n+q).factorial:ℂ)/n.factorial
lemma seaMetric_ne(N K:ℕ):seaMetric N K≠0:=by
 unfold seaMetric
 exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero N) (prod_ne_zero_iff.mpr (fun i _=>by exact_mod_cast Nat.factorial_ne_zero (K+i.val)))

theorem true_sea_norm(N K:ℕ):
 (∫z,conj (slater (@occupied N K) z)*slater (@occupied N K) z ∂ensemble (Fin N))=seaMetric N K:=by
 rw [slater_norm _ (occupied_injective K)]
 rfl

lemma overlap_integrable(u v:Fin N→ℕ):
 Integrable (fun z=>conj (slater u z)*slater v z) (ensemble (Fin N)):=by
 simp_rw [slater_pair]
 exact integrable_finsetSum _ (fun p _=>integrable_finsetSum _ (fun r _=>pair_integrable _ _ p r))

theorem pair_mismatch(K q:ℕ)(i j:Fin N)(hq:0<q)(ne:i≠j)(H:allowed q i)(p r:Perm N):
 (∫z,rowPair (raised (occupied K) q i) (raised (occupied K) q j) p r z ∂ensemble (Fin N))=0:=by
 unfold rowPair ensemble
 rw [integral_const_mul,integral_fintype_prod_eq_prod]
 simp_rw [bare_overlap]
 have G:raised (occupied K) q i (p (r.symm i))≠raised (occupied K) q j (r (r.symm i)):=by
   rw [Equiv.apply_symm_apply]
   exact distinct_allowed_ranges K q hq i j ne H _
 rw [prod_eq_zero (mem_univ (r.symm i)) (if_neg G),mul_zero]

theorem true_distinct_overlap(K q:ℕ)(hq:0<q)(i j:Fin N)(ne:i≠j)(H:allowed q i):
 (∫z,conj (slater (raised (occupied K) q i) z)*slater (raised (occupied K) q j) z ∂ensemble (Fin N))=0:=by
 simp_rw [slater_pair]
 rw [integral_finsetSum _ (fun p _=>integrable_finsetSum _ (fun r _=>pair_integrable _ _ p r))]
 simp_rw [integral_finsetSum _ (fun r _=>pair_integrable _ _ _ r),pair_mismatch K q i j hq ne H]
 simp

theorem true_allowed_norm(K q:ℕ)(i:Fin N)(H:allowed q i):
 (∫z,conj (slater (raised (occupied K) q i) z)*slater (raised (occupied K) q i) z ∂ensemble (Fin N))=
 seaMetric N K*rising (K+i.val) q:=by
 rw [slater_norm _ (allowed_injective K q i H)]
 have A(j:Fin N):((raised (occupied K) q i j).factorial:ℂ)=
   ((K+j.val).factorial:ℂ)*(if j=i then rising (K+i.val) q else 1):=by
   by_cases E:j=i
   · subst j
     simp only [raised,ite_true,occupied,rising]
     field_simp
   · simp [raised,E,occupied]
 simp_rw [A,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,seaMetric]
 ring

def traceWave(N K q:ℕ)(z:Fin N→ℂ):ℂ:=levelTrace q z*slater (occupied K) z
def movedWave(K q:ℕ)(i:Fin N)(z:Fin N→ℂ):ℂ:=
 if allowed q i then slater (raised (occupied K) q i) z else 0

theorem wave_expansion(K q:ℕ)(hq:0<q)(z:Fin N→ℂ):
 traceWave N K q z=∑i:Fin N,movedWave K q i z:=by
 rw [traceWave,actual_trace_row_insertion]
 apply sum_congr rfl;intro i _
 by_cases H:allowed q i
 · simp [movedWave,H]
 · simp [movedWave,H,pauli_collision K q i hq H z]

lemma moved_integrable(K q:ℕ)(i j:Fin N):
 Integrable (fun z=>conj (movedWave K q i z)*movedWave K q j z) (ensemble (Fin N)):=by
 by_cases A:allowed q i <;>by_cases B:allowed q j <;>simp [movedWave,A,B]
 exact overlap_integrable _ _

theorem true_moved_pair(K q:ℕ)(hq:0<q)(i j:Fin N):
 (∫z,conj (movedWave K q i z)*movedWave K q j z ∂ensemble (Fin N))=
 if i=j∧allowed q i then seaMetric N K*rising (K+i.val) q else 0:=by
 by_cases E:i=j
 · subst j
   by_cases H:allowed q i
   · simp only [movedWave,H,if_true,and_self]
     simpa using true_allowed_norm K q i H
   · simp [movedWave,H]
 · by_cases A:allowed q i <;>by_cases B:allowed q j
   · simp only [movedWave,A,B,if_true,E,false_and,if_false]
     exact true_distinct_overlap K q hq i j E A
   · simp [movedWave,A,B,E]
   · simp [movedWave,A,B,E]
   · simp [movedWave,A,B,E]

def measuredPair(N K q:ℕ):ℂ:=
 (∫z,conj (traceWave N K q z)*traceWave N K q z ∂ensemble (Fin N))/seaMetric N K

theorem actual_winding_HHLL(N K q:ℕ)(hq:0<q):
 measuredPair N K q=∑i:Fin N,if allowed q i then rising (K+i.val) q else 0:=by
 unfold measuredPair
 simp_rw [wave_expansion K q hq,map_sum,sum_mul,mul_sum]
 rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>moved_integrable K q i j))]
 simp_rw [integral_finsetSum _ (fun j _=>moved_integrable K q _ j),true_moved_pair K q hq]
 have S(i:Fin N):(∑j:Fin N,if i=j∧allowed q i then seaMetric N K*rising (K+i.val) q else 0)=
      if allowed q i then seaMetric N K*rising (K+i.val) q else 0:=by
   by_cases H:allowed q i <;>simp [H]
 simp_rw [S]
 have G:(∑i:Fin N,if allowed q i then seaMetric N K*rising (K+i.val) q else 0)=
   seaMetric N K*∑i:Fin N,if allowed q i then rising (K+i.val) q else 0:=by
   rw [mul_sum]
   apply sum_congr rfl;intro i _;split_ifs <;>simp
 rw [G,mul_div_cancel_left₀ _ (seaMetric_ne N K)]

#print axioms true_distinct_overlap
#print axioms true_allowed_norm
#print axioms actual_winding_HHLL
end AdS5CFT4.Protected.RectangleWinding
