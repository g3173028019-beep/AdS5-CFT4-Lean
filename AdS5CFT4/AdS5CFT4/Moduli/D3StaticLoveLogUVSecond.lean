import AdS5CFT4.Moduli.D3StaticLoveLogEndpoints
import AdS5CFT4.Moduli.BFScreenHorizonUV

/-! The true second derivative logarithm of the actual horizon mode.
Subtract the independently verified half-Gauss divergence; the
remaining genuine coefficient difference is summable. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.StaticLove
open Real Filter Set Finset
open scoped Topology BigOperators
open AdS5CFT4.Moduli.BFScreen (hc hc_pos hc_bounds h0 half_real_series uvFinite remSum_cont actual_h0_subtract_log)

def gErr(n:ℕ):ℝ:=hc n-((n:ℝ)+1)/((n:ℝ)+2)*hc (n+1)

theorem hc_decr(n:ℕ):hc (n+1)≤hc n:=by
  rw [hc_step]
  apply mul_le_of_le_one_left (hc_pos n).le
  apply (div_le_one (by positivity)).mpr
  have N:0≤(n:ℝ):=by positivity
  nlinarith

theorem gErr_split(n:ℕ):
    gErr n=hc n-hc (n+1)+hc (n+1)/((n:ℝ)+2):=by
  unfold gErr
  field_simp [show (n:ℝ)+2≠0 by positivity]
  ring

theorem gErr_nonneg(n:ℕ):0≤gErr n:=by
  rw [gErr_split]
  exact add_nonneg (sub_nonneg.mpr (hc_decr n)) (by positivity [hc_pos (n+1)])

theorem hc_sub_partial(n:ℕ):∑j∈range n,(hc j-hc (j+1))=hc 0-hc n:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [sum_range_succ,ih];ring

theorem hc_sub_sum:HasSum (fun n:ℕ=>hc n-hc (n+1)) (hc 0):=by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n=>sub_nonneg.mpr (hc_decr n)) _).mpr
  have L:=hc_tendsto_zero.const_sub (hc 0)
  rw [sub_zero] at L
  exact L.congr (fun n=>(hc_sub_partial n).symm)

theorem hc_div_summable:Summable (fun n:ℕ=>hc (n+1)/((n:ℝ)+2)):=by
  have S:Summable (fun n:ℕ=>1/(π*((n:ℝ)+1)^2)):=by
    have H:=((summable_one_div_nat_pow (p:=2)).mpr (by decide)).mul_left (π⁻¹)
    have T:= (summable_nat_add_iff 1).mpr H
    apply T.congr
    intro n
    push_cast
    field_simp [pi_ne_zero,show (n:ℝ)+1≠0 by positivity] <;>ring
  apply S.of_nonneg_of_le (fun n=>div_nonneg (hc_pos _).le (by positivity)) _
  intro n
  have H:hc (n+1)≤1/(π*((n:ℝ)+1)):=by
    exact_mod_cast (hc_bounds (Nat.succ_pos n)).2
  calc
    _≤(1/(π*((n:ℝ)+1)))/((n:ℝ)+2):=div_le_div_of_nonneg_right H (by positivity)
    _≤(1/(π*((n:ℝ)+1)))/((n:ℝ)+1):=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _=_:=by rw [div_div,pow_two,mul_assoc]

theorem gErr_summable:Summable gErr:=
    (hc_sub_sum.summable.add hc_div_summable).congr (fun n=>(gErr_split n).symm)

def errPart(q:ℝ):ℝ:=∑'n:ℕ,q^n*gErr n
def g2Finite:ℝ:=(uvFinite-∑'n:ℕ,gErr n)/4

theorem errPart_cont:ContinuousOn errPart (Icc (0:ℝ) 1):=by
  unfold errPart
  apply continuousOn_tsum (u:=gErr)
  · intro n;fun_prop
  · exact gErr_summable
  · intro n q hq
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hq.1 _) (gErr_nonneg n))]
    exact mul_le_of_le_one_left (gErr_nonneg n) (pow_le_one₀ hq.1 hq.2)

theorem actual_g2_relation {q:ℝ}(q0:0≤q)(q1:q<1):g2 q=(h0 q-errPart q)/4:=by
  have A:|q|<1:=by rwa [abs_of_nonneg q0]
  have J:=(g2_series A).mul_left 4
  have H:=(half_real_series q0 q1).sub J
  have D:HasSum (fun n:ℕ=>q^n*gErr n) (h0 q-4*g2 q):=by
    convert H using 1
    funext n
    unfold gErr
    ring
  rw [errPart,D.tsum_eq]
  ring

theorem half_log_limit:Tendsto (fun q:ℝ=>h0 q+log (1-q)/π) (𝓝[<]1) (𝓝 uvFinite):=by
  have L:=(remSum_cont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left approach_interval
  have E:BFScreen.remSum 1=uvFinite:=by simp [BFScreen.remSum,BFScreen.uvFinite]
  rw [E] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with q hq
  exact (actual_h0_subtract_log hq.1.le hq.2).symm

theorem actual_g2_log_finite:
    Tendsto (fun q=>g2 q+log (1-q)/(4*π)) (𝓝[<]1) (𝓝 g2Finite):=by
  have L:=(errPart_cont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left approach_interval
  have E:errPart 1=∑'n:ℕ,gErr n:=by simp [errPart]
  rw [E] at L
  have J:=(half_log_limit.sub L).div_const 4
  apply J.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with q hq
  rw [actual_g2_relation hq.1.le hq.2]
  ring

#print axioms actual_g2_relation
#print axioms actual_g2_log_finite
end AdS5CFT4.Moduli.FullBlackD3.StaticLove
