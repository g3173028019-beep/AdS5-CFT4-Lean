import AdS5CFT4.SUSY.RadialDuhamelSmearedPairs
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
/-! Genuine rectangular spectral cutoff convergence of the
countable smeared physical pair sum. Absolute summability was
established from the actual weighted Gram and kernel. Arbitrary
finite matched-index cutoffs exhaust the ordered pair domain;
a range cutoff is a particular cofinal sequence. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open Filter BigOperators Finset
open scoped Topology

lemma finite_square_cofinal:Tendsto (fun s:Finset ℕ=>s ×ˢ s) atTop atTop:=by
  apply tendsto_atTop.mpr
  intro p
  filter_upwards [eventually_ge_atTop ((p.image Prod.fst)∪(p.image Prod.snd))] with s hs
  intro q hq
  rw [Finset.mem_product]
  exact ⟨hs (mem_union_left _ (mem_image_of_mem _ hq)),hs (mem_union_right _ (mem_image_of_mem _ hq))⟩

theorem actual_smeared_pair_cutoff(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(u v:ℕ→ℂ)(σ τ a:ℝ)
    (hτ:0≤τ)(G:∀i,a≤E i)
    (SU:Summable (fun i=>Complex.normSq (u i)))
    (SV:Summable (fun i=>Complex.normSq (v i)))
    (SC:Summable (fun p:ℕ×ℕ=>Complex.normSq (smearSource E σ C p.1 p.2))):
    Tendsto (fun s:Finset ℕ=>∑i∈s,∑j∈s,smearedPair E C u v σ τ (i,j)) atTop
      (𝓝 (∑'p:ℕ×ℕ,smearedPair E C u v σ τ p)):=by
  have S:=actual_smeared_pair_abs_summable E C u v σ τ a hτ G SU SV SC
  have J:=S.of_norm.hasSum
  change Tendsto (fun s:Finset (ℕ×ℕ)=>∑p∈s,smearedPair E C u v σ τ p) atTop
    (𝓝 (∑'p:ℕ×ℕ,smearedPair E C u v σ τ p)) at J
  have R:=J.comp finite_square_cofinal
  simpa only [Function.comp_def,Finset.sum_product] using R

theorem actual_smeared_range_cutoff(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(u v:ℕ→ℂ)(σ τ a:ℝ)
    (hτ:0≤τ)(G:∀i,a≤E i)
    (SU:Summable (fun i=>Complex.normSq (u i)))
    (SV:Summable (fun i=>Complex.normSq (v i)))
    (SC:Summable (fun p:ℕ×ℕ=>Complex.normSq (smearSource E σ C p.1 p.2))):
    Tendsto (fun n:ℕ=>∑i∈range n,∑j∈range n,smearedPair E C u v σ τ (i,j)) atTop
      (𝓝 (∑'p:ℕ×ℕ,smearedPair E C u v σ τ p)):=
  (actual_smeared_pair_cutoff E C u v σ τ a hτ G SU SV SC).comp tendsto_finset_range

#print axioms actual_smeared_pair_cutoff
#print axioms actual_smeared_range_cutoff
end AdS5CFT4.SUSY.RadialDuhamel
