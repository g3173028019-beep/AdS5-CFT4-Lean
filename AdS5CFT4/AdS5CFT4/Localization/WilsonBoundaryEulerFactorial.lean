import AdS5CFT4.Localization.WilsonBoundaryEulerIntegral
/-! For every fixed positive integer mirror charge, the finite
Euler-gap expression telescopes to finitely many logs and a
factorial. The remaining large cell cutoff limit is exact. This
derives the source (159) constant without a Binet/Gamma input. -/
noncomputable section
open Real Complex Set MeasureTheory Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

def finiteLogs(a N:ℕ):ℝ:=∑n∈Finset.range N,Real.log (1+(a:ℝ)/(n+1:ℝ))
def endLogs(a N:ℕ):ℝ:=∑j∈Finset.range a,Real.log ((N:ℝ)+j+1)

lemma logShift(a n:ℕ):
    Real.log (1+(a+1:ℕ)/(n+1:ℝ))-Real.log (1+(a:ℝ)/(n+1:ℝ))=
      Real.log ((n:ℝ)+a+2)-Real.log ((n:ℝ)+a+1):=by
  push_cast
  have N:0<(n:ℝ)+1:=by positivity
  have A:0<(n:ℝ)+a+1:=by positivity
  have B:0<(n:ℝ)+a+2:=by positivity
  rw [show 1+((a:ℝ)+1)/((n:ℝ)+1)=((n:ℝ)+a+2)/((n:ℝ)+1) by field_simp [N.ne'];ring,
    show 1+(a:ℝ)/((n:ℝ)+1)=((n:ℝ)+a+1)/((n:ℝ)+1) by field_simp [N.ne'];ring,
    Real.log_div B.ne' N.ne',Real.log_div A.ne' N.ne']
  ring

lemma telescopeShift(a N:ℕ):
    ∑n∈Finset.range N,(Real.log ((n:ℝ)+a+2)-Real.log ((n:ℝ)+a+1))=
      Real.log ((N:ℝ)+a+1)-Real.log ((a:ℝ)+1):=by
  induction N with
  | zero=>simp
  | succ N IH=>
    rw [Finset.sum_range_succ,IH]
    push_cast
    rw [show (N:ℝ)+1+a+1=(N:ℝ)+a+2 by ring]
    ring

lemma finiteLogs_succ(a N:ℕ):finiteLogs (a+1) N-finiteLogs a N=
    Real.log ((N:ℝ)+a+1)-Real.log ((a:ℝ)+1):=by
  unfold finiteLogs
  rw [←Finset.sum_sub_distrib]
  simp_rw [logShift,telescopeShift]

lemma factorial_log(a:ℕ):∑j∈Finset.range a,Real.log ((j:ℝ)+1)=Real.log (a.factorial:ℝ):=by
  induction a with
  | zero=>simp
  | succ a IH=>
    rw [Finset.sum_range_succ,IH,Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero a)]
    ring

lemma finiteLogs_end(a N:ℕ):finiteLogs a N=endLogs a N-Real.log (a.factorial:ℝ):=by
  induction a with
  | zero=>simp [finiteLogs,endLogs]
  | succ a IH=>
    have E:=finiteLogs_succ a N
    rw [IH] at E
    unfold endLogs at E ⊢
    rw [Finset.sum_range_succ,Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero a)]
    linarith
lemma logMarg_sum(a N:ℕ):
    ∑n∈Finset.range N,logMarg (a:ℝ) ((n+1:ℕ):ℝ)=2*finiteLogs a N:=by
  unfold logMarg finiteLogs
  push_cast
  rw [Finset.mul_sum]

def smallLogs(a N:ℕ):ℝ:=∑j∈Finset.range a,Real.log (1+((j:ℝ)+1)/N)

lemma endLogs_split(a N:ℕ)(H:0<N):endLogs a N=(a:ℝ)*Real.log N+smallLogs a N:=by
  have H':0<(N:ℝ):=by exact_mod_cast H
  unfold endLogs smallLogs
  have E(j:ℕ):Real.log ((N:ℝ)+j+1)=Real.log N+Real.log (1+((j:ℝ)+1)/N):=by
    rw [←Real.log_mul H'.ne' (by positivity),show (N:ℝ)*(1+((j:ℝ)+1)/N)=(N:ℝ)+j+1 by field_simp [H'.ne'] <;> ring]
  simp_rw [E,Finset.sum_add_distrib]
  simp [nsmul_eq_mul]

lemma gapAverage_simplified(a N:ℕ)(A:0<a)(H:0<N):
    gapAverage a N=2*(((N:ℝ)+a)*Real.log (1+(a:ℝ)/N)-(a:ℝ)*Real.log a+Real.log (a.factorial:ℝ)-smallLogs a N):=by
  have H':0<(N:ℝ):=by exact_mod_cast H
  have A':0<(a:ℝ):=by exact_mod_cast A
  rw [gapAverage_exact A' N,logMarg_sum,finiteLogs_end,endLogs_split a N H]
  unfold logPrim
  simp only [zero_add,zero_mul,sub_zero]
  rw [show Real.log ((N:ℝ)+a)=Real.log N+Real.log (1+(a:ℝ)/N) by
    rw [←Real.log_mul H'.ne' (by positivity),show (N:ℝ)*(1+(a:ℝ)/N)=(N:ℝ)+a by field_simp [H'.ne'] <;> ring]]
  ring

lemma smallLogs_limit(a:ℕ):Tendsto (smallLogs a) atTop (𝓝 0):=by
  unfold smallLogs
  have H(j:ℕ):Tendsto (fun N:ℕ=>Real.log (1+((j:ℝ)+1)/N)) atTop (𝓝 0):=by
    have T:Tendsto (fun N:ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have U:Tendsto (fun N:ℕ=>1+((j:ℝ)+1)/N) atTop (𝓝 1):=by
      simpa [div_eq_mul_inv] using (T.const_mul ((j:ℝ)+1)).const_add 1
    simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num:(1:ℝ)≠0)).tendsto.comp U
  simpa using (tendsto_finsetSum (Finset.range a) (fun j _=>H j))

lemma largeLog_limit(a:ℕ):Tendsto (fun N:ℕ=>((N:ℝ)+a)*Real.log (1+(a:ℝ)/N)) atTop (𝓝 (a:ℝ)):=by
  have H:=(Real.tendsto_mul_log_one_add_div_atTop (a:ℝ)).comp tendsto_natCast_atTop_atTop
  have U:Tendsto (fun N:ℕ=>Real.log (1+(a:ℝ)/N)) atTop (𝓝 0):=by
    have T:Tendsto (fun N:ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have J:Tendsto (fun N:ℕ=>1+(a:ℝ)/N) atTop (𝓝 1):=by
      simpa [div_eq_mul_inv] using (T.const_mul (a:ℝ)).const_add 1
    simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num:(1:ℝ)≠0)).tendsto.comp J
  have E:=H.add (U.const_mul (a:ℝ))
  simpa only [Function.comp_def,mul_zero,add_zero,←add_mul] using E

theorem strongConstant_factorial(a:ℕ)(A:0<a):
    strongConstant a=2*((a:ℝ)*Real.log a-a-Real.log (a.factorial:ℝ)):=by
  have A':0<(a:ℝ):=by exact_mod_cast A
  have H:=((((largeLog_limit a).sub_const ((a:ℝ)*Real.log a)).add_const (Real.log (a.factorial:ℝ))).sub (smallLogs_limit a)).const_mul 2
  have T:Tendsto (gapAverage a) atTop (𝓝 (2*((a:ℝ)-(a:ℝ)*Real.log a+Real.log (a.factorial:ℝ)))):=by
    rw [sub_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N Np
    exact (gapAverage_simplified a N A Np).symm
  have E:=tendsto_nhds_unique (gapAverage_limit A') T
  linarith

#print axioms strongConstant_factorial
end AdS5CFT4.Localization.BoundaryDressing
