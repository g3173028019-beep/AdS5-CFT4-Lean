import AdS5CFT4.Localization.WindingEntropy

/-! # Actual all-rank Laguerre polynomial at extensive negative argument
The upper tilt applies to the entire positive finite sum. For the lower
bound a single explicit integer m=floor(νN) already has precisely the
same exponential rate, even when the source converges rather than being
fixed at each rank. -/
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.HighWinding
open CanonicalObservable

theorem assoc_pos {N : ℕ} (hn : 0<N) {x : ℝ} (hx : 0≤x) : 0<associatedAtNeg N x := by
  unfold associatedAtNeg;apply sum_pos' (fun j _ ↦ by positivity)
  exact ⟨0,Finset.mem_range.mpr hn,by simp;exact_mod_cast hn⟩

def mode (ν : ℝ) (n : ℕ) := ⌊ν*n⌋₊
def selected (ν : ℝ) (n : ℕ) := min (mode ν n+1) n

theorem mode_lt {ν : ℝ} (hp : 0<ν) (hq : ν<1) {N : ℕ} (hn : 0<N) : mode ν N<N := by
  apply (Nat.floor_lt (mul_nonneg hp.le (Nat.cast_nonneg N))).mpr
  have n : (0:ℝ)<N := by exact_mod_cast hn
  nlinarith only [mul_lt_mul_of_pos_right hq n]

theorem representations {ν : ℝ} (hp : 0<ν) (hq : ν<1) :
    Tendsto (fun N ↦ filling N (selected ν N)) atTop (𝓝 ν) := by
  have H := (tendsto_nat_floor_mul_div_atTop hp.le).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have J := H.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  simp only [add_zero] at J
  apply J.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change (mode ν n:ℝ)/n+1/n=(selected ν n:ℝ)/n
  rw [show selected ν n=mode ν n+1 from min_eq_left (mode_lt hp hq hn),Nat.cast_add,Nat.cast_one,add_div]

theorem extensive_laguerre {ν : ℝ} (hp : 0<ν) (hq : ν<1)
    (A : ℕ → ℝ) (limA : Tendsto A atTop (𝓝 (ν^2/(1-ν)))) :
    Tendsto (fun N : ℕ ↦ log (associatedAtNeg N (N*A N))/N) atTop (𝓝 (ν-log (1-ν))) := by
  let a := ν^2/(1-ν)
  let d := ν/(1-ν)
  have v : 0<1-ν := by linarith
  have ap : 0<a := div_pos (sq_pos_of_pos hp) v
  have dp : 0<d := div_pos hp v
  have mT := tendsto_nat_floor_mul_atTop ν hp
  have mf : Tendsto (fun N ↦ filling N (mode ν N)) atTop (𝓝 ν) :=
    (tendsto_nat_floor_mul_div_atTop hp.le).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have jT := representations hp hq
  have B := choose_rate hp hq (selected ν) (fun N ↦ min_le_right ..) jT
  have P := poisson_rate hp ap (mode ν) A mT mf limA
  have low := B.add P
  have L : binEntropy ν+ν*(1+log (a/ν))=ν-log (1-ν) := by
    have eq : a/ν=ν/(1-ν) := by unfold a;field_simp
    rw [eq,log_div hp.ne' v.ne'];simp [binEntropy,log_inv];ring
  rw [L] at low
  have c := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (log d)
  have upper := (((tendsto_const_nhds (x:=log (1+d))).add (limA.div_const d))).sub c
  have U : log (1+d)+a/d=ν-log (1-ν) := by
    have q : 1+d=(1-ν)⁻¹ := by unfold d;field_simp;ring
    rw [q,log_inv];unfold a d;field_simp;ring
  change Tendsto _ _ (𝓝 ((log (1+d)+a/d)-(log d)*0)) at upper
  rw [mul_zero,sub_zero,U] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low upper
  · filter_upwards [eventually_ge_atTop 1,limA.eventually (lt_mem_nhds ap)] with N hn hA
    change 0<A N at hA
    have n : (0:ℝ)<N := by exact_mod_cast hn
    let m := mode ν N
    have mlt : m<N := mode_lt hp hq hn
    have Z : selected ν N=m+1 := min_eq_left mlt
    have pos : (0:ℝ)<N.choose (m+1) := by exact_mod_cast Nat.choose_pos mlt
    have po : 0<poisson m (N*A N) := div_pos (pow_pos (mul_pos n hA) _) (by positivity)
    have term : (N.choose (m+1):ℝ)*poisson m (N*A N)≤associatedAtNeg N (N*A N) := by
      unfold associatedAtNeg poisson;rw [←mul_div_assoc]
      exact single_le_sum (f:=fun i : ℕ ↦ (N.choose (i+1):ℝ)*((N:ℝ)*A N)^i/i.factorial)
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr mlt)
    have H := div_le_div_of_nonneg_right (log_le_log (mul_pos pos po) term) n.le
    rw [log_mul pos.ne' po.ne',add_div] at H
    simpa only [Z] using H
  · filter_upwards [eventually_ge_atTop 1,limA.eventually (lt_mem_nhds ap)] with N hn hA
    change 0<A N at hA
    have n : (0:ℝ)<N := by exact_mod_cast hn
    have H := log_le_log (assoc_pos hn (mul_pos n hA).le) (upper_tilt N (mul_pos n hA).le dp)
    rw [log_mul (div_pos (pow_pos (by positivity) _) dp).ne' (exp_pos _).ne',
      log_div (pow_pos (by positivity) _).ne' dp.ne',log_pow,log_exp] at H
    apply (div_le_iff₀ n).mpr
    convert H using 1 <;> field_simp <;> ring
#print axioms extensive_laguerre
end AdS5CFT4.Localization.HighWinding
