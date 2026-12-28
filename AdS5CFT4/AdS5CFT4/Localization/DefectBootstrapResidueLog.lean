import AdS5CFT4.Localization.DefectBootstrapResidueSeries
/-! The exact residue is 85/6−20 log 2. The logarithmic terms
are evaluations of the complete absolutely convergent mode sums,
not a cutoff fit; their cancellation fixes the small positive residue. -/
noncomputable section
open Real Filter Set MeasureTheory Finset
open scoped Topology
namespace AdS5CFT4.Localization.DefectBootstrap

def logMode(m n:ℕ):ℝ:=(1/2:ℝ)^n/((n:ℝ)+m)
def logTail(m:ℕ):ℝ:=∑'n,logMode m n

lemma log_mode_sum{m:ℕ}(M:0 < m):Summable (logMode m):=by
  apply Summable.of_nonneg_of_le (f:=fun n:ℕ=>(1/2:ℝ)^n)
  · intro n;unfold logMode;positivity
  · intro n
    unfold logMode
    apply div_le_self (by positivity)
    have T:(1:ℝ)≤(m:ℝ):=by exact_mod_cast M
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma log_tail_one:logTail 1=2*Real.log 2:=by
  have L:=Real.hasSum_pow_div_log_of_abs_lt_one (x:=1/2) (by norm_num)
  have A:=L.mul_left (2:ℝ)
  have E:(fun n:ℕ=>2*((1/2:ℝ)^(n+1)/(n+1)))=logMode 1:=by
    funext n
    unfold logMode
    rw [pow_succ]
    norm_num
    ring
  rw [E] at A
  have R:=A.tsum_eq
  unfold logTail
  rw [R]
  norm_num
  rw [show (1/2:ℝ)=2⁻¹ by norm_num,Real.log_inv]
  ring

lemma log_tail_succ{m:ℕ}(M:0 < m):
    logTail (m+1)=2*(logTail m-1/(m:ℝ)):=by
  have S: (∑i∈range 1,logMode m i)+(∑'i:ℕ,logMode m (i+1))=logTail m:=
    (log_mode_sum M).sum_add_tsum_nat_add 1
  have E:(fun i:ℕ=>logMode m (i+1))=(fun i:ℕ=>(1/2:ℝ)*logMode (m+1) i):=by
    funext i
    unfold logMode
    push_cast
    rw [pow_succ]
    have P:0<(i:ℝ)+m+1:=by positivity
    field_simp <;>ring
  rw [E,tsum_mul_left,sum_range_one] at S
  change logMode m 0+(1/2:ℝ)*logTail (m+1)=logTail m at S
  have Q:logMode m 0=1/(m:ℝ):=by simp [logMode]
  rw [Q] at S
  linarith only [S]

lemma log_tail_two:logTail 2=4*log 2-2:=by
  change logTail (1+1) = _
  rw [log_tail_succ (by decide : 0 < (1:ℕ)),log_tail_one]
  norm_num <;> ring

lemma log_tail_three:logTail 3=8*log 2-5:=by
  change logTail (2+1) = _
  rw [log_tail_succ (by decide : 0 < (2:ℕ)),log_tail_two]
  norm_num <;> ring

lemma log_tail_four:logTail 4=16*log 2-32/3:=by
  change logTail (3+1) = _
  rw [log_tail_succ (by decide : 0 < (3:ℕ)),log_tail_three]
  norm_num <;> ring

lemma log_tail_five:logTail 5=32*log 2-131/6:=by
  change logTail (4+1) = _
  rw [log_tail_succ (by decide : 0 < (4:ℕ)),log_tail_four]
  norm_num <;> ring

lemma actual_mode_partial_fraction(n:ℕ):modeMass n=
    5*(logMode 2 n-3*logMode 3 n+3*logMode 4 n-logMode 5 n):=by
  unfold modeMass logMode
  rw [pow_succ]
  push_cast
  have A:0<(n:ℝ)+2:=by positivity
  have B:0<(n:ℝ)+3:=by positivity
  have C:0<(n:ℝ)+4:=by positivity
  have D:0<(n:ℝ)+5:=by positivity
  field_simp [A.ne',B.ne',C.ne',D.ne'] <;>ring

theorem actual_residue_exact:simpleResidue=85/6-20*Real.log 2:=by
  rw [actual_residue_series]
  simp_rw [actual_mode_partial_fraction]
  rw [tsum_mul_left]
  have A:=log_mode_sum (m:=2) (by decide)
  have B:Summable (fun n:ℕ=>3*logMode 3 n):=(log_mode_sum (m:=3) (by decide)).mul_left 3
  have C:Summable (fun n:ℕ=>3*logMode 4 n):=(log_mode_sum (m:=4) (by decide)).mul_left 3
  have D:=log_mode_sum (m:=5) (by decide)
  rw [Summable.tsum_sub ((A.sub B).add C) D,Summable.tsum_add (A.sub B) C,
    Summable.tsum_sub A B,tsum_mul_left,tsum_mul_left]
  change 5*(logTail 2-3*logTail 3+3*logTail 4-logTail 5)=_
  rw [log_tail_two,log_tail_three,log_tail_four,log_tail_five]
  ring

theorem exact_simple_threshold:
    Tendsto (fun a:ℝ=>(a-1)*I2 a) (𝓝[>] 1) (𝓝 (85/6-20*Real.log 2)):=by
  rw [←actual_residue_exact]
  exact actual_simple_threshold

#print axioms actual_residue_exact
#print axioms exact_simple_threshold
end AdS5CFT4.Localization.DefectBootstrap
