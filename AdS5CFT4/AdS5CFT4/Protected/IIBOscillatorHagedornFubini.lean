import AdS5CFT4.Protected.IIBOscillatorHagedornLog
noncomputable section
namespace AdS5CFT4.Protected.IIBOscillatorHagedorn
open Real Filter Set Finset
open scoped Topology
private theorem rows_columns (f:ℕ→ℕ→ℝ) (g:ℕ→ℝ) (hf:∀k n,0≤f k n)
    (P:Summable (fun p:ℕ×ℕ=>f p.1 p.2)) (H:∀n,HasSum (fun k=>f k n) (g n)):
    Summable g := by
 have P' : Summable ((fun p:ℕ×ℕ=>f p.1 p.2) ∘ (Equiv.prodComm ℕ ℕ)) := P.comp_injective (Equiv.prodComm ℕ ℕ).injective
 have P'' : Summable (fun p:ℕ×ℕ=>f p.2 p.1) := P'
 have T:=((summable_prod_of_nonneg (fun p:ℕ×ℕ=>hf p.2 p.1)).1 P'').2
 simp_rw [(H _).tsum_eq] at T
 exact T
private theorem commute_sum(f:ℕ→ℕ→ℝ)(P:Summable (fun p:ℕ×ℕ=>f p.1 p.2)):
    (∑'k,∑'n,f k n)=∑'n,∑'k,f k n:=P.tsum_comm.symm
theorem modeLog_summable(t:ℝ)(ht:0<t):Summable (modeLog t):=by
 have H:=rows_columns (pairTerm t) (fun n=>modeLog t n/2) (pair_nonneg t) (pair_sum t ht) (true_column_sum t ht)
 have E:(fun n:ℕ=>(2:ℝ)*(modeLog t n/2))=modeLog t:=by funext n;ring
 have J:=H.mul_left (2:ℝ)
 rw [E] at J
 exact J

def logZ(t:ℝ):ℝ:=log 16+8*∑'n,modeLog t n
/-- True finite nonzero-mode trace from independent bosonic/fermionic occupations. -/
def finiteZ(t:ℝ)(M:ℕ):ℝ:=16*∏n∈range M,((1+q t n)/(1-q t n))^8
lemma factor_pos(t:ℝ)(ht:0<t)(n:ℕ):0<((1+q t n)/(1-q t n))^8:=pow_pos (div_pos (by linarith [(q_range t ht n).1]) (sub_pos.mpr (q_range t ht n).2)) _
theorem actual_finite_log(t:ℝ)(ht:0<t)(M:ℕ):log (finiteZ t M)=log 16+8*∑n∈range M,modeLog t n:=by
 unfold finiteZ
 rw [log_mul (by norm_num) (prod_pos (fun n _=>factor_pos t ht n)).ne',Real.log_prod (fun n _=>(factor_pos t ht n).ne')]
 have E(n:ℕ):log (((1+q t n)/(1-q t n))^8)=8*modeLog t n:=by
  rw [Real.log_pow,Real.log_div (show 0<1+q t n by linarith [(q_range t ht n).1]).ne' (sub_pos.mpr (q_range t ht n).2).ne'];norm_num [modeLog]
 simp_rw [E,←mul_sum]
theorem actual_trace_log_limit(t:ℝ)(ht:0<t):Tendsto (fun M:ℕ=>log (finiteZ t M)) atTop (𝓝 (logZ t)):=by
 simp_rw [actual_finite_log t ht]
 unfold logZ
 exact (((modeLog_summable t ht).hasSum.tendsto_sum_nat).const_mul 8).const_add _

theorem actual_Lambert(t:ℝ)(ht:0<t):logZ t=log 16+16*∑'k,rowValue t k:=by
 have H: (∑'k,∑'n,pairTerm t k n)=∑'n,∑'k,pairTerm t k n:=commute_sum (pairTerm t) (pair_sum t ht)
 simp_rw [(true_row_sum t ht _).tsum_eq,(true_column_sum t ht _).tsum_eq] at H
 unfold logZ
 rw [H,tsum_div_const];ring
#print axioms modeLog_summable
#print axioms actual_finite_log
#print axioms actual_Lambert
end AdS5CFT4.Protected.IIBOscillatorHagedorn
