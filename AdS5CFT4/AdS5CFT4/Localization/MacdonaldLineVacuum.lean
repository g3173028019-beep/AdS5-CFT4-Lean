import AdS5CFT4.Localization.MacdonaldLineOperator
/-! # Arbitrary-rank regular evaluation of a forward/reverse minuscule line
The true neutral shift coefficient at the Nahm-pole evaluation point
(1,t,…,tⁿ) is a product of two contiguous telescopes. This is not the
constant-function vacuum action. All inactive forward channels vanish. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.MacdonaldLine

def vacuum(t:ℝ):Config ℝ:=fun i↦t^i
theorem vacuum_distinct{t:ℝ}(ht:0<t)(ht1:t<1){i j:ℕ}(h:i≠j):
    vacuum t i≠vacuum t j:=by
  unfold vacuum
  rcases lt_or_gt_of_ne h with H|H
  · exact (pow_lt_pow_right_of_lt_one₀ ht ht1 H).ne'
  · exact (pow_lt_pow_right_of_lt_one₀ ht ht1 H).ne
theorem active_distinct{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1)
    {n j:ℕ}(hj:j<n):shift q n (vacuum t) n≠shift q n (vacuum t) j:=by
  rw [shift_self,shift_other q (by omega)]
  unfold vacuum
  have H:t^n<t^j:=pow_lt_pow_right_of_lt_one₀ ht ht1 hj
  nlinarith [show 0<t^n by positivity]
theorem inactive{t:ℝ}(n:ℕ){i:ℕ}(hi:i<n):
    plusCoef (n+1) t (vacuum t) i=0:=by
  unfold plusCoef
  apply prod_eq_zero (i:=i+1)
  · simp only [mem_erase,mem_range];omega
  · unfold vacuum
    rw [pow_succ];ring
private theorem erase_last(n:ℕ):(range (n+1)).erase n=range n:=by
  ext i;simp only [mem_erase,mem_range];omega
private theorem telescope_plus{t:ℝ}(ht:0<t)(ht1:t<1)(n:ℕ):
    ∏j∈range n,(1-t^(j+2))/(1-t^(j+1))=(1-t^(n+1))/(1-t):=by
  induction n with
  | zero=>simp [sub_ne_zero.mpr ht1.ne']
  | succ n ih=>
    rw [prod_range_succ,ih]
    have H:(1-t^(n+1))≠0:=(sub_pos.mpr (pow_lt_one₀ ht.le ht1 (by omega))).ne'
    have T:1-t≠0:=sub_ne_zero.mpr ht1.ne'
    field_simp [H,T]
private theorem telescope_minus{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1)(n:ℕ):
    ∏j∈range n,(1-q*t^j)/(1-q*t^(j+1))=(1-q)/(1-q*t^n):=by
  induction n with
  | zero=>simp [sub_ne_zero.mpr hq1.ne']
  | succ n ih=>
    rw [prod_range_succ,ih]
    have H:∀k:ℕ,1-q*t^k≠0:=by
      intro k
      have Q:t^k≤1:=pow_le_one₀ ht.le ht1.le
      exact (sub_pos.mpr (show q*t^k<1 by nlinarith)).ne'
    field_simp [H]
theorem plus_active{t:ℝ}(ht:0<t)(ht1:t<1)(n:ℕ):
    plusCoef (n+1) t (vacuum t) n=(1-t^(n+1))/(1-t):=by
  rw [plusCoef,erase_last]
  unfold vacuum
  calc
    _ = ∏j∈range n,(1-t^(n-1-j+2))/(1-t^(n-1-j+1)):=by
      apply prod_congr rfl;intro j hj
      simp only [mem_range] at hj
      have E:j+(n-1-j+1)=n:=by omega
      have E2:j+(n-1-j+2)=n+1:=by omega
      have T:t^n<t^j:=pow_lt_pow_right_of_lt_one₀ ht ht1 hj
      have H:1-t^(n-1-j+1)≠0:=(sub_pos.mpr (pow_lt_one₀ ht.le ht1 (by omega))).ne'
      have J:t^j≠0:=pow_ne_zero _ ht.ne'
      have P:t^n=t^j*t^(n-1-j+1):=by rw [←pow_add,E]
      have P2:t*t^n=t^j*t^(n-1-j+2):=by rw [←pow_add,E2,pow_succ];ring
      apply (div_eq_div_iff (sub_ne_zero.mpr T.ne) H).2
      rw [P2,P];ring
    _ = ∏j∈range n,(1-t^(j+2))/(1-t^(j+1)):=prod_range_reflect (fun j↦(1-t^(j+2))/(1-t^(j+1))) n
    _ = _:=telescope_plus ht ht1 n
theorem minus_active{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1)(n:ℕ):
    minusCoef (n+1) t (shift q n (vacuum t)) n=(1-q)/(1-q*t^n):=by
  rw [minusCoef,erase_last]
  calc
    _ = ∏j∈range n,(1-q*t^(n-1-j))/(1-q*t^(n-1-j+1)):=by
      apply prod_congr rfl;intro j hj
      have J:j<n:=mem_range.mp hj
      have E:j+(n-1-j+1)=n:=by omega
      have E0:j+(n-1-j)+1=n:=by omega
      rw [shift_self,shift_other q (by omega)]
      unfold vacuum
      have P:t^n=t^j*t^(n-1-j+1):=by rw [←pow_add,E]
      have P0:t⁻¹*(q*t^n)=q*t^j*t^(n-1-j):=by
        rw [show t^n=t^(j+(n-1-j)+1) by rw [E0],pow_succ,pow_add]
        field_simp [ht.ne']
      rw [P0,P]
      have H:1-q*t^(n-1-j+1)≠0:=by
        have Q:t^(n-1-j+1)≤1:=pow_le_one₀ ht.le ht1.le
        exact (sub_pos.mpr (show q*t^(n-1-j+1)<1 by nlinarith)).ne'
      have J0:t^j≠0:=pow_ne_zero _ ht.ne'
      have R:t^j-q*(t^j*t^(n-1-j+1))≠0:=by
        rw [show t^j-q*(t^j*t^(n-1-j+1))=t^j*(1-q*t^(n-1-j+1)) by ring]
        exact mul_ne_zero J0 H
      field_simp [H,R,J0] <;> ring
    _ = ∏j∈range n,(1-q*t^j)/(1-q*t^(j+1)):=prod_range_reflect (fun j↦(1-q*t^j)/(1-q*t^(j+1))) n
    _ = _:=telescope_minus hq hq1 ht ht1 n
theorem first_forward{q t:ℝ}(ht:0<t)(ht1:t<1)(n:ℕ)(f:Obs ℝ):
    Hplus (n+1) q t f (vacuum t)=
      (1-t^(n+1))/(1-t)*f (shift q n (vacuum t)):=by
  unfold Hplus
  rw [sum_range_succ]
  have E:∑i∈range n,plusCoef (n+1) t (vacuum t) i*f (shift q i (vacuum t))=0:=by
    apply sum_eq_zero;intro i hi
    rw [inactive n (mem_range.mp hi),zero_mul]
  rw [E,zero_add,plus_active ht ht1]
theorem fundamental_regular_return{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1)(n:ℕ):
    zeroShift (n+1) q t (vacuum t)=(1-t^(n+1))*(1-q)/((1-t)*(1-q*t^n)):=by
  unfold zeroShift
  rw [sum_range_succ]
  have E:∑i∈range n,plusCoef (n+1) t (vacuum t) i*minusCoef (n+1) t (shift q i (vacuum t)) i=0:=by
    apply sum_eq_zero;intro i hi
    rw [inactive n (mem_range.mp hi),zero_mul]
  rw [E,zero_add,plus_active ht ht1,minus_active hq hq1 ht ht1,div_mul_div_comm]
#print axioms first_forward
#print axioms fundamental_regular_return
end AdS5CFT4.Localization.MacdonaldLine
