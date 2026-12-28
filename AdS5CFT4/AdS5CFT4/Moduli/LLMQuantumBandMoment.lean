import AdS5CFT4.Moduli.LLMQuantumRadialExact
/-! All polynomial radial moments of the true coherent symbol
of a filled interval [a m,b m) converge to the corresponding
sharp black annulus. This treats unbounded polynomial probes
through an exact factorial telescoping identity, not merely
the L¹ dominated-convergence result for fixed integrable tests. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.QuantumMoments
open Real Set Filter Finset
open scoped BigOperators Topology

def levels(a b m:ℕ):Finset ℕ:=range (b*m) \ range (a*m)
theorem levels_mem(a b m n:ℕ):n∈levels a b m↔a*m≤n ∧ n<b*m:=by simp [levels,and_comm]

theorem factorial_difference(n k:ℕ):
    ((n+1).ascFactorial (k+1):ℝ)-(n.ascFactorial (k+1):ℝ)=
      (k+1)*((n+1).ascFactorial k:ℝ):=by
  have E:(n:ℝ)*((n+1).ascFactorial k:ℝ)=((n+k:ℕ):ℝ)*(n.ascFactorial k:ℝ):=by
    exact_mod_cast (Nat.succ_ascFactorial n k)
  rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ]
  push_cast at *
  nlinarith only [E]

theorem factorial_range(k T:ℕ):
    (k+1:ℝ)*(∑n∈range T,((n+1).ascFactorial k:ℝ))=(T.ascFactorial (k+1):ℝ):=by
  induction T with
  | zero=>simp [Nat.zero_ascFactorial]
  | succ n ih=>
    rw [sum_range_succ,mul_add,ih]
    have E:=factorial_difference n k
    push_cast at *
    linarith only [E]

theorem factorial_interval{k a b m:ℕ}(AB:a≤b):
    (k+1:ℝ)*(∑n∈levels a b m,((n+1).ascFactorial k:ℝ))=
      ((b*m).ascFactorial (k+1):ℝ)-((a*m).ascFactorial (k+1):ℝ):=by
  have S:range (a*m)⊆range (b*m):=by
    intro n H
    exact mem_range.mpr ((mem_range.mp H).trans_le (Nat.mul_le_mul_right m AB))
  have E:=sum_sdiff S (f:=fun n=>((n+1).ascFactorial k:ℝ))
  change (∑n∈levels a b m,((n+1).ascFactorial k:ℝ))+(∑n∈range (a*m),((n+1).ascFactorial k:ℝ))=
      ∑n∈range (b*m),((n+1).ascFactorial k:ℝ) at E
  linear_combination (k+1:ℝ)*E+factorial_range k (b*m)-factorial_range k (a*m)

def normalizedAsc(a k m:ℕ):ℝ:=((a*m).ascFactorial k:ℝ)/(m:ℝ)^k

theorem normalized_asc_limit(a k:ℕ):
    Tendsto (normalizedAsc a k) atTop (𝓝 ((a:ℝ)^k)):=by
  induction k with
  | zero=>
    have E:normalizedAsc a 0 = fun _ : ℕ=>(1:ℝ):=by funext m;simp [normalizedAsc]
    rw [E,pow_zero]
    exact tendsto_const_nhds
  | succ k I=>
    have H:Tendsto (fun m:ℕ=>(m:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have T:=((H.const_mul (k:ℝ)).const_add (a:ℝ)).mul I
    simp only [mul_zero,add_zero] at T
    rw [←pow_succ'] at T
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m M
    have E:(m:ℝ)≠0:=by exact_mod_cast M.ne'
    unfold normalizedAsc
    rw [Nat.ascFactorial_succ,Nat.cast_mul,pow_succ]
    push_cast
    field_simp [E]
    <;>ring

theorem exact_scaled_interval{k a b m:ℕ}(AB:a≤b)(M:0<m):
    scaledMoment (levels a b m) k (m:ℝ)=
      (normalizedAsc b (k+1) m-normalizedAsc a (k+1) m)/(k+1):=by
  rw [real_scaling _ _ (by exact_mod_cast M),measured_factorial]
  unfold normalizedAsc
  have E:=factorial_interval (k:=k) (m:=m) AB
  field_simp [show (m:ℝ)≠0 by exact_mod_cast M.ne']
  nlinarith only [E]

theorem actual_band_limit{k a b:ℕ}(AB:a≤b):
    Tendsto (fun m:ℕ=>scaledMoment (levels a b m) k (m:ℝ)) atTop
      (𝓝 (((b:ℝ)^(k+1)-(a:ℝ)^(k+1))/(k+1))):=by
  have T:=((normalized_asc_limit b (k+1)).sub (normalized_asc_limit a (k+1))).div_const (k+1:ℝ)
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m M
  exact (exact_scaled_interval AB M).symm

#print axioms factorial_difference
#print axioms factorial_interval
#print axioms actual_band_limit
end AdS5CFT4.Moduli.LLM.QuantumMoments
