import AdS5CFT4.Perturbative.TwistTwoGaugeTwoLoop
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery
/-! # Genuine continued harmonic sum and the two small-real-spin coefficients
The usual convergent digamma difference series is used on s≥0, with
the simple reciprocal shift for -1<s<0. Its positive integer values
follow from the actual previously checked telescoping rows. Dominated
summation proves the first two small-positive-spin coefficients. The
physical selection of this even-signature continuation, rather than
an arbitrary function interpolating integer values, is explicit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwo
open Real Filter Set
open scoped Topology BigOperators

def Hmode(s:ℝ)(n:ℕ):ℝ:=s/(pos n*(pos n+s))
def HC(s:ℝ):ℝ:=∑'n,Hmode s n
def hnorm(s:ℝ)(n:ℕ):ℝ:=1/(pos n*(pos n+s))
def hnorm2(s:ℝ)(n:ℕ):ℝ:=1/(pos n^2*(pos n+s))
abbrev nearZero:=𝓝[>] (0:ℝ)

theorem Hmode_bound {s:ℝ}(S:0≤s)(n:ℕ):
    0≤Hmode s n∧Hmode s n≤s/(pos n)^2:=by
  have P:=pos_pos n
  unfold Hmode
  constructor
  · positivity
  · apply div_le_div_of_nonneg_left S (by positivity)
    nlinarith [mul_nonneg P.le S]

theorem Hmode_summable {s:ℝ}(S:0≤s):Summable (Hmode s):=
  ((powers_summable (p:=2) (by decide)).mul_left s |>.congr
    (g:=fun n:ℕ=>s/(pos n)^2) (fun n=>by ring)).of_nonneg_of_le
    (fun n=>(Hmode_bound S n).1) (fun n=>(Hmode_bound S n).2)

theorem HC_nat(n:ℕ):HC n=H n:=by
  cases n with
  | zero=>simp [HC,Hmode,H]
  | succ m=>
    have E(n:ℕ):Hmode (m+1:ℕ) n=(pos m)^2*term m n:=by
      unfold Hmode term pos
      push_cast
      field_simp (disch:=positivity) <;>ring
    unfold HC
    simp_rw [E,tsum_mul_left,(row_sum m).tsum_eq]
    field_simp [(pos_pos m).ne']

theorem HC_mono {a b:ℝ}(A:0≤a)(B:a≤b):HC a≤HC b:=by
  unfold HC
  apply (Hmode_summable A).tsum_le_tsum _ (Hmode_summable (A.trans B))
  intro n
  have P:=pos_pos n
  have B0:=A.trans B
  unfold Hmode
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr B) (sq_nonneg (pos n))]

theorem HC_nonneg {s:ℝ}(S:0≤s):0≤HC s:=tsum_nonneg fun n=>(Hmode_bound S n).1

theorem pos_near:∀ᶠw in nearZero,0<w:=self_mem_nhdsWithin
theorem unit_near:∀ᶠw in nearZero,0<w∧w<1:=by
  filter_upwards [pos_near,(gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with w P Q
  exact ⟨P,Q⟩

theorem HC_shift_cont (k:ℕ):Tendsto (fun w:ℝ=>HC ((k:ℝ)+w)) nearZero (𝓝 (H k)):=by
  rw [←HC_nat k]
  unfold HC
  have F:Summable (fun n:ℕ=>((k:ℝ)+1)/(pos n)^2):=
    ((powers_summable (p:=2) (by decide)).mul_left ((k:ℝ)+1)).congr (fun n=>by ring)
  apply tendsto_tsum_of_dominated_convergence F
  · intro n
    have P:ContinuousAt (fun w:ℝ=>Hmode ((k:ℝ)+w) n) 0:=by
      unfold Hmode
      fun_prop (disch:=have :=pos_pos n;positivity)
    simpa using P.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [unit_near] with w W n
    have A:0≤(k:ℝ)+w:=add_nonneg (Nat.cast_nonneg _) W.1.le
    rw [Real.norm_of_nonneg (Hmode_bound A n).1]
    exact (Hmode_bound A n).2.trans
      (div_le_div_of_nonneg_right (by linarith [W.2]) (sq_nonneg _))

theorem hnorm_summable {w:ℝ}(W:0≤w):Summable (hnorm w):=by
  apply (powers_summable (p:=2) (by decide)).of_nonneg_of_le
  · intro n;unfold hnorm;have :=pos_pos n;positivity
  · intro n;have P:=pos_pos n;unfold hnorm
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg P.le W])

theorem hnorm2_summable {w:ℝ}(W:0≤w):Summable (hnorm2 w):=by
  apply cube_summable.of_nonneg_of_le
  · intro n;unfold hnorm2;have :=pos_pos n;positivity
  · intro n;have P:=pos_pos n;unfold hnorm2 cube
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg (sq_nonneg (pos n)) W])

theorem norm_limit:Tendsto (fun w:ℝ=>∑'n,hnorm w n) nearZero (𝓝 (Z 2)):=by
  unfold Z
  apply tendsto_tsum_of_dominated_convergence (powers_summable (p:=2) (by decide))
  · intro n
    have P:ContinuousAt (fun w:ℝ=>hnorm w n) 0:=by
      unfold hnorm;fun_prop (disch:=have :=pos_pos n;positivity)
    simpa [hnorm,pow_two] using P.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [pos_near] with w W n
    have P:=pos_pos n
    unfold hnorm
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg P.le W.le])

theorem norm2_limit:Tendsto (fun w:ℝ=>∑'n,hnorm2 w n) nearZero (𝓝 (Z 3)):=by
  unfold Z
  apply tendsto_tsum_of_dominated_convergence cube_summable
  · intro n
    have P:ContinuousAt (fun w:ℝ=>hnorm2 w n) 0:=by
      unfold hnorm2;fun_prop (disch:=have :=pos_pos n;positivity)
    simpa [hnorm2,pow_succ] using P.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [pos_near] with w W n
    have P:=pos_pos n
    unfold hnorm2 cube
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg (sq_nonneg (pos n)) W.le])

theorem HC_first:Tendsto (fun w:ℝ=>HC w/w) nearZero (𝓝 (Z 2)):=by
  apply norm_limit.congr'
  filter_upwards [pos_near] with w W
  unfold HC
  simp_rw [show ∀n,Hmode w n=w*hnorm w n by intro n;unfold Hmode hnorm;ring,tsum_mul_left]
  field_simp [W.ne']

theorem HC_second:Tendsto (fun w:ℝ=>(HC w-w*Z 2)/w^2) nearZero (𝓝 (-Z 3)):=by
  apply norm2_limit.neg.congr'
  filter_upwards [pos_near] with w W
  have F:∀n:ℕ,Hmode w n-w/(pos n)^2= -w^2*hnorm2 w n:=by
    intro n;unfold Hmode hnorm2
    have P:=pos_pos n
    field_simp (disch:=positivity) <;>ring
  have S:=Hmode_summable W.le
  have Q:Summable (fun n:ℕ=>w/(pos n)^2):=
    ((powers_summable (p:=2) (by decide)).mul_left w).congr (fun n=>by ring)
  have R:=S.tsum_sub Q
  change (∑'n,(Hmode w n-w/(pos n)^2))=HC w-(∑'n,w/(pos n)^2) at R
  rw [tsum_congr F,tsum_mul_left] at R
  have U:(∑'n:ℕ,w/(pos n)^2)=w*Z 2:=by unfold Z;simp_rw [div_eq_mul_inv,one_mul,tsum_mul_left]
  rw [U] at R
  rw [←R]
  field_simp [W.ne']


end AdS5CFT4.Perturbative.TwistTwo
#print axioms AdS5CFT4.Perturbative.TwistTwo.HC_second
