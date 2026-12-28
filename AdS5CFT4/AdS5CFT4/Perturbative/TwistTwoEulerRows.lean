import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic
/-! # Absolutely convergent Euler weight-three double family
Use true harmonic sums with shifted positive indices m+1,n+1.
The row sum is a telescoping harmonic difference, no formal rearrangement
of divergent harmonic sums. Joint absolute convergence follows from a
product of p=3/2 majorants. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwo
open Real Filter Finset
open scoped Topology BigOperators

def pos(n:ℕ):ℝ:=n+1
def H(n:ℕ):ℝ:=∑k∈range n,1/pos k
def term(m n:ℕ):ℝ:=1/(pos m*pos n*(pos m+pos n))
def chi(n:ℕ):ℝ:=(-1)^(n+1)
def Z(p:ℕ):ℝ:=∑'n:ℕ,1/(pos n)^p

theorem pos_pos(n:ℕ):0<pos n:=by unfold pos;positivity
theorem term_nonneg(m n:ℕ):0≤term m n:=by unfold term pos;positivity
theorem H_succ(n:ℕ):H (n+1)=H n+1/pos n:=by simp [H,sum_range_succ]
theorem pos_tendsto:Tendsto pos atTop atTop:=by
  have K:Tendsto (fun n:ℕ=>((n+1:ℕ):ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop
  simpa only [Nat.cast_add,Nat.cast_one] using K
theorem pos_inv_tendsto:Tendsto (fun n:ℕ=>1/pos n) atTop (𝓝 0):=by
  simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp pos_tendsto

def maj(n:ℕ):ℝ:=1/(pos n*√(pos n))
theorem maj_summable:Summable maj:=by
  have E:∀n:ℕ,maj n=1/pos n^(3/2:ℝ):=by
    intro n;unfold maj
    have K:pos n*√(pos n)=pos n^(3/2:ℝ):=by
      calc
        _=(pos n)^(1:ℝ)*(pos n)^(1/2:ℝ):=by rw [rpow_one,sqrt_eq_rpow]
        _=_:=by rw [←Real.rpow_add (pos_pos n)];norm_num
    rw [K]
  have S:= (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by norm_num:(1:ℝ)<3/2))
  have V:Summable (fun n:ℕ=>1/pos n^(3/2:ℝ)):=by simpa only [pos,Nat.cast_add,Nat.cast_one] using S
  exact V.congr (fun n=>(E n).symm)

theorem joint_bound(m n:ℕ):term m n≤maj m*maj n:=by
  have M:=pos_pos m;have N:=pos_pos n
  have K:√(pos m*pos n)≤pos m+pos n:=(sqrt_le_iff).2 ⟨by positivity,by nlinarith [mul_pos M N]⟩
  rw [sqrt_mul M.le] at K
  unfold term maj
  rw [one_div_mul_one_div,show pos m*√(pos m)*(pos n*√(pos n))=
    pos m*pos n*(√(pos m)*√(pos n)) by ring]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left K (mul_pos M N).le)

theorem joint_summable:Summable (fun p:ℕ×ℕ=>term p.1 p.2):=
  (maj_summable.mul_of_nonneg maj_summable (fun n=>by unfold maj pos;positivity)
    (fun n=>by unfold maj pos;positivity)).of_nonneg_of_le
    (fun p=>term_nonneg _ _) (fun p=>joint_bound _ _)

theorem row_partial(m N:ℕ):
    (∑n∈range N,term m n)=(H (m+1)-(∑k∈range (m+1),1/pos (N+k)))/(pos m)^2:=by
  have P:=pos_pos m
  have E(n:ℕ):term m n=(1/pos n-1/pos (m+1+n))/(pos m)^2:=by
    unfold term pos
    have K:0<(m:ℝ)+1+(n+1):=by positivity
    push_cast
    field_simp (disch:=positivity) <;>ring
  simp_rw [E]
  rw [←sum_div,sum_sub_distrib]
  congr 1
  have A:=sum_range_add (fun k:ℕ=>1/pos k) (m+1) N
  have B:=sum_range_add (fun k:ℕ=>1/pos k) N (m+1)
  rw [Nat.add_comm N (m+1)] at B
  unfold H
  linarith only [A,B]

theorem row_sum(m:ℕ):HasSum (term m) (H (m+1)/(pos m)^2):=by
  apply (hasSum_iff_tendsto_nat_of_nonneg (term_nonneg m) _).2
  have D(k:ℕ):Tendsto (fun N:ℕ=>1/pos (N+k)) atTop (𝓝 0):=by
    exact pos_inv_tendsto.comp (tendsto_add_atTop_nat k)
  have V:=tendsto_finsetSum (range (m+1)) (fun k _=>D k)
  rw [sum_const_zero] at V
  have W:=(V.const_sub (H (m+1))).div_const ((pos m)^2)
  rw [sub_zero] at W
  exact W.congr' (Eventually.of_forall fun N=>(row_partial m N).symm)

theorem chi_abs(n:ℕ):|chi n|=1:=by simp [chi,abs_pow]
theorem signed_summable (a b:ℕ→ℝ) (A:∀n,|a n|≤1)(B:∀n,|b n|≤1):
    Summable (fun p:ℕ×ℕ=>a p.1*b p.2*term p.1 p.2):=by
  apply (joint_summable.of_nonneg_of_le (g:=fun p:ℕ×ℕ=>|a p.1*b p.2*term p.1 p.2|)
    (fun _=>abs_nonneg _) ?_).of_abs
  intro p
  rw [abs_mul,abs_mul,abs_of_nonneg (term_nonneg _ _)]
  have K:=mul_le_mul (A p.1) (B p.2) (abs_nonneg _) zero_le_one
  simpa using mul_le_mul_of_nonneg_right K (term_nonneg p.1 p.2)

end AdS5CFT4.Perturbative.TwistTwo
#print axioms AdS5CFT4.Perturbative.TwistTwo.row_sum
#print axioms AdS5CFT4.Perturbative.TwistTwo.joint_summable
