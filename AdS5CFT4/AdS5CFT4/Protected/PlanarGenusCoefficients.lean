import AdS5CFT4.Protected.PlanarGenusDefect

/-! Actual original finite-rank Gram coefficients at each loop
 defect. Taking the limit of each finite sewing sum separately
 gives the first derivative of every normalized Gram entry and
 the second diagonal derivative (the first diagonal coefficient
 vanishes by the genuine transposition/sign obstruction). -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Matrix Finset Filter
open AdS5CFT4.Protected.Planar (cycles_le maximal_loops loop_one leadingCount leading_off_class)
open AdS5CFT4.Protected.ColorLoops (cycles loopPerm actual_loop_gram)
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open scoped Classical Topology
local instance genusCoeffFinite(p:ℕ):Fintype (Shape p):=Fintype.ofFinite _
local instance genusCoeffEq(p:ℕ):DecidableEq (Shape p):=Classical.decEq _

def loopCoeff{k p:ℕ}(i j:Shape p):ℂ:=∑r:TraceType p,if loopDefect (rep i) (rep j) r=k then 1 else 0

def lowOrder(p k N:ℕ)(i j:Shape p):ℂ:=∑r:TraceType p,
 if loopDefect (rep i) (rep j) r<k then ((N:ℂ)⁻¹)^(loopDefect (rep i) (rep j) r) else 0

lemma defect_zero{p:ℕ}(s t r:TraceType p):loopDefect s t r=0 ↔ t*r=r*s:=by
 unfold loopDefect
 have H:=cycles_le (loopPerm s t r)
 rw [←loop_one,←maximal_loops]
 omega

lemma loopCoeff_zero{p:ℕ}(i j:Shape p):loopCoeff (k:=0) i j=limitGram p i j:=by
 unfold loopCoeff
 simp_rw [defect_zero]
 have E:(∑r:TraceType p,if rep j*r=r*rep i then (1:ℂ) else 0)=leadingCount (rep i) (rep j):=by
  unfold leadingCount
  simp [Fintype.card_subtype]
 rw [E]
 by_cases H:i=j
 · subst j;rw [limitGram,Matrix.diagonal_apply_eq];rfl
 · rw [leading_off_class _ _ (different_rep_type H),limitGram,Matrix.diagonal_apply_ne _ H,Nat.cast_zero]

lemma gramScale_series(p N:ℕ)(hN:0<N)(i j:Shape p):gramScale p N i j=
 ∑r:TraceType p,((N:ℂ)⁻¹)^(loopDefect (rep i) (rep j) r):=by
 unfold gramScale traceOf
 rw [actual_loop_gram,Finset.sum_div]
 apply sum_congr rfl;intro r hr
 have E:cycles (loopPerm (rep i) (rep j) r)≤p:=cycles_le _
 have H:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 unfold loopDefect
 rw [inv_pow]
 field_simp [H]
 rw [←pow_add,Nat.add_sub_of_le E]

lemma lowOrder_one(p N:ℕ)(i j:Shape p):lowOrder p 1 N i j=limitGram p i j:=by
 rw [←loopCoeff_zero]
 unfold lowOrder loopCoeff
 apply sum_congr rfl;intro r hr
 let d:=loopDefect (rep i) (rep j) r
 change (if d<1 then ((N:ℂ)⁻¹)^d else 0)=(if d=0 then 1 else 0)
 by_cases h:d=0
 · simp [h]
 · simp [h,show ¬d<1 by omega]

lemma lowOrder_two_diag(p N:ℕ)(i:Shape p):lowOrder p 2 N i i=limitGram p i i:=by
 rw [←loopCoeff_zero]
 unfold lowOrder loopCoeff
 apply sum_congr rfl;intro r hr
 let d:=loopDefect (rep i) (rep i) r
 have H:d≠1:=diagonal_no_defect_one _ _
 change (if d<2 then ((N:ℂ)⁻¹)^d else 0)=(if d=0 then 1 else 0)
 by_cases h:d=0
 · simp [h]
 · simp [h,show ¬d<2 by omega]

lemma single_defect_limit(k d:ℕ):Tendsto (fun N:ℕ=>if d<k then 0 else ((N:ℂ)⁻¹)^(d-k)) atTop (𝓝 (if d=k then 1 else 0)):=by
 by_cases h:d<k
 · simp [h,show d≠k by omega]
 · simp only [if_neg h]
   by_cases E:d=k
   · subst d;simp
   · have H:d-k≠0:=by omega
     have T: Tendsto (fun N:ℕ=>((N:ℂ)⁻¹)^(d-k)) atTop (𝓝 ((0:ℂ)^(d-k))):=(tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℂ)).pow _
     simpa [h,E,H] using T

theorem actual_gram_scaled_coefficient(p k:ℕ)(i j:Shape p):
 Tendsto (fun N:ℕ=>(N:ℂ)^k*(gramScale p N i j-lowOrder p k N i j)) atTop (𝓝 (loopCoeff (k:=k) i j)):=by
 have H:=tendsto_finsetSum (univ:Finset (TraceType p)) (fun r _=>single_defect_limit k (loopDefect (rep i) (rep j) r))
 change Tendsto (fun N:ℕ=>∑r:TraceType p,if loopDefect (rep i) (rep j) r<k then 0 else ((N:ℂ)⁻¹)^(loopDefect (rep i) (rep j) r-k)) atTop (𝓝 (loopCoeff (k:=k) i j)) at H
 apply H.congr'
 filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
 rw [gramScale_series p N (by omega) i j,lowOrder,←sum_sub_distrib,mul_sum]
 apply sum_congr rfl;intro r hr
 let d:=loopDefect (rep i) (rep j) r
 change (if d<k then 0 else ((N:ℂ)⁻¹)^(d-k))=(N:ℂ)^k*(((N:ℂ)⁻¹)^d-(if d<k then ((N:ℂ)⁻¹)^d else 0))
 by_cases e:d<k
 · simp [e]
 · rw [if_neg e,if_neg e,sub_zero]
   have K:(N:ℂ)^k*((N:ℂ)⁻¹)^k=1:=by rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast (show N≠0 by omega)))]
   calc _=(N:ℂ)^k*(((N:ℂ)⁻¹)^k*((N:ℂ)⁻¹)^(d-k)):=by rw [←mul_assoc,K,one_mul]
        _=_:=by rw [←pow_add,show k+(d-k)=d by omega]

theorem actual_gram_first(p:ℕ)(i j:Shape p):
 Tendsto (fun N:ℕ=>(N:ℂ)*(gramScale p N i j-limitGram p i j)) atTop (𝓝 (loopCoeff (k:=1) i j)):=by
 simpa [lowOrder_one] using actual_gram_scaled_coefficient p 1 i j

theorem actual_gram_second_diag(p:ℕ)(i:Shape p):
 Tendsto (fun N:ℕ=>(N:ℂ)^2*(gramScale p N i i-limitGram p i i)) atTop (𝓝 (loopCoeff (k:=2) i i)):=by
 simpa [lowOrder_two_diag] using actual_gram_scaled_coefficient p 2 i i

#print axioms loopCoeff_zero
#print axioms actual_gram_first
#print axioms actual_gram_second_diag
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
