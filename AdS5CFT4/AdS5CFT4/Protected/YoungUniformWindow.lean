import AdS5CFT4.Protected.YoungUniformGram
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Quantitative simultaneous fixed-charge Gram estimate and
growing-charge window J²/N→0, uniformly for *all* actual
Young-coefficient packets, even when their dimension changes.
The comparison metric is explicitly coefficient Euclidean. -/
noncomputable section
namespace AdS5CFT4.Protected.YoungUniform
open Real Finset Filter
open AdS4CFT3.D4FluxActualSingleFlavorFixedSector (Labels)
open scoped Topology

def deviation(N J:ℕ):ℝ:=∑j∈range J,(j:ℝ)/N
lemma deviation_nonneg(N J:ℕ):0≤deviation N J:=by unfold deviation;positivity
lemma deviation_bound(N J:ℕ):deviation N J≤(J:ℝ)^2/N:=by
 unfold deviation
 rw [←sum_div]
 apply div_le_div_of_nonneg_right _ (by positivity)
 calc (∑j∈range J,(j:ℝ))≤∑j∈range J,(J:ℝ):=sum_le_sum (fun j hj=>by exact_mod_cast Nat.le_of_lt (mem_range.mp hj))
   _=_:=by simp [pow_two]

theorem actual_lower_product{N J:ℕ}(hN:0<N)(h:J≤N):
 1-deviation N J≤normalizedLower N J:=by
 induction J with
 | zero=>simp [deviation,normalizedLower]
 | succ J ih=>
   have p:(J:ℝ)/N≤1:=(div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast (show J≤N by omega))
   have q:0≤(J:ℝ)/N:=by positivity
   rw [deviation,sum_range_succ,normalizedLower,prod_range_succ,←deviation,←normalizedLower]
   calc 1-(deviation N J+(J:ℝ)/N) ≤
       (1-deviation N J)*(1-(J:ℝ)/N):=by nlinarith [mul_nonneg (deviation_nonneg N J) q]
     _≤_:=mul_le_mul_of_nonneg_right (ih (by omega)) (sub_nonneg.mpr p)

theorem actual_upper_product(N J:ℕ):normalizedUpper N J≤exp (deviation N J):=by
 induction J with
 | zero=>simp [deviation,normalizedUpper]
 | succ J ih=>
   rw [deviation,sum_range_succ,normalizedUpper,prod_range_succ,←deviation,←normalizedUpper,exp_add]
   exact mul_le_mul ih (by simpa [add_comm] using Real.add_one_le_exp ((J:ℝ)/N)) (by positivity) (exp_nonneg _)

theorem normalized_order_one{N J:ℕ}(hN:0<N)(h:J≤N):
 normalizedLower N J≤1∧1≤normalizedUpper N J:=by
 unfold normalizedLower normalizedUpper
 constructor
 · calc (∏j∈range J,(1-(j:ℝ)/N))≤∏j∈range J,(1:ℝ):=by
          apply Finset.prod_le_prod₀
          · intro j hj
            exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast Nat.le_trans (Nat.le_of_lt (mem_range.mp hj)) h))
          · intro j _;linarith [show 0≤(j:ℝ)/N by positivity]
       _=1:=by simp
 · calc 1=∏j∈range J,(1:ℝ):=by simp
       _≤_:=by
         apply Finset.prod_le_prod₀
         · intro j hj;norm_num
         · intro j hj;exact le_add_of_nonneg_right (by positivity)

theorem actual_uniform_packet{N J:ℕ}(hN:0<N)(h:J≤N)(c:Labels N J→ℂ)
 (H:0<referenceNorm N J c):
 1-deviation N J≤normalizedGram N J c/referenceNorm N J c∧
 normalizedGram N J c/referenceNorm N J c≤exp (deviation N J):=by
 obtain ⟨A,B⟩:=actual_gram_bounds hN h c
 exact ⟨le_trans (actual_lower_product hN h) ((le_div_iff₀ H).mpr A),
   le_trans ((div_le_iff₀ H).mpr B) (actual_upper_product N J)⟩

theorem deviation_limit(J:ℕ→ℕ)
 (small:Tendsto (fun N:ℕ=>(J N:ℝ)^2/N) atTop (𝓝 0)):
 Tendsto (fun N=>deviation N (J N)) atTop (𝓝 0):=by
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
 · exact Eventually.of_forall (fun N=>deviation_nonneg N (J N))
 · exact Eventually.of_forall (fun N=>deviation_bound N (J N))

theorem entire_growing_window(J:ℕ→ℕ)(c:(N:ℕ)→Labels N (J N)→ℂ)
 (domain:∀ᶠ N in atTop,0<N∧J N≤N∧0<referenceNorm N (J N) (c N))
 (small:Tendsto (fun N:ℕ=>(J N:ℝ)^2/N) atTop (𝓝 0)):
 Tendsto (fun N=>normalizedGram N (J N) (c N)/referenceNorm N (J N) (c N)) atTop (𝓝 1):=by
 have T:=deviation_limit J small
 have A:Tendsto (fun N=>1-deviation N (J N)) atTop (𝓝 1):=by simpa using T.const_sub 1
 have B:Tendsto (fun N=>exp (deviation N (J N))) atTop (𝓝 1):=by
   simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp T)
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' A B
 · filter_upwards [domain] with N h
   exact (actual_uniform_packet h.1 h.2.1 (c N) h.2.2).1
 · filter_upwards [domain] with N h
   exact (actual_uniform_packet h.1 h.2.1 (c N) h.2.2).2

#print axioms actual_uniform_packet
#print axioms entire_growing_window
end AdS5CFT4.Protected.YoungUniform
