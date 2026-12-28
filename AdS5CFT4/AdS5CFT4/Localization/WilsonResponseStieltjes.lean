import AdS5CFT4.Localization.WilsonZeroResponse
import AdS5CFT4.Localization.WilsonResponseDisk
/-! The finite-rank physical SU(N) response has a positive-axis Stieltjes
logarithmic derivative. Its actual poles are the already verified simple
Laguerre roots (physical coupling normalization), not external spectral
parameters. Subtract the exact fixed-rank linear term before taking the
bounded saturated response. -/
noncomputable section
open Real Finset Filter Complex
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros

def remainder(n:ℕ)(x:ℝ):ℝ:=∑r∈rootSet n,x/(x+sPole n r)

theorem response_stieltjes(n:ℕ){x:ℝ}(X:0<x):
    circleResponse (circleSU (n+1)) x=(coeffSU n*x+remainder n x)/(2*π^2):=by
  have M:W n (x:ℂ)=(circleSU (n+1) x:ℂ):=by
    simpa only [circleSU,Nat.cast_succ] using measured n X.le
  have W0:W n (x:ℂ)≠0:=by rw [M];exact_mod_cast (circle_pos n X.le).ne'
  have A:=derivative_sum W0
  have E:deriv (W n) (x:ℂ)/W n (x:ℂ)=
      ((coeffSU n+∑r∈rootSet n,1/(x+sPole n r):ℝ):ℂ):=by
    push_cast
    calc
      _=deriv (W n) (x:ℂ)/W n (x:ℂ)-(coeffSU n:ℂ)+(coeffSU n:ℂ):=by ring
      _=_:=by rw [A];ring
  rw [←physical_response n X,response,E]
  have F:(x:ℂ)/(2*(π:ℂ)^2)=((x/(2*π^2):ℝ):ℂ):=by push_cast;rfl
  rw [F,←Complex.ofReal_mul,Complex.ofReal_re]
  unfold remainder
  have G:x*(∑r∈rootSet n,1/(x+sPole n r))=∑r∈rootSet n,x/(x+sPole n r):=by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    ring
  calc
    _=(coeffSU n*x+x*(∑r∈rootSet n,1/(x+sPole n r)))/(2*π^2):=by ring
    _=_:=by rw [G]

lemma remainder_nonneg(n:ℕ){x:ℝ}(X:0≤x):0≤remainder n x:=by
  apply sum_nonneg
  intro r R
  exact div_nonneg X (add_pos_of_nonneg_of_pos X (sPole_pos n R)).le

theorem remainder_lt_rank{n:ℕ}(N:0<n){x:ℝ}(X:0≤x):remainder n x<n:=by
  have S:(rootSet n).Nonempty:=card_pos.mp (by rw [rootSet_card];exact N)
  have H:remainder n x<∑_r∈rootSet n,(1:ℝ):=by
    unfold remainder
    exact sum_lt_sum_of_nonempty S (fun r R=> (div_lt_one (add_pos_of_nonneg_of_pos X (sPole_pos n R))).mpr
      (lt_add_of_pos_right x (sPole_pos n R)))
  simpa only [sum_const,nsmul_eq_mul,mul_one,rootSet_card] using H

theorem remainder_saturates(n:ℕ):
    Tendsto (remainder n) atTop (𝓝 (n:ℝ)):=by
  have H(r:ℂ):Tendsto (fun x:ℝ=>x/(x+sPole n r)) atTop (𝓝 1):=by
    have T:Tendsto (fun x:ℝ=>1-(sPole n r)/(x+sPole n r)) atTop (𝓝 (1-0)):=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id))
    rw [sub_zero] at T
    apply T.congr'
    filter_upwards [eventually_gt_atTop (max 0 (-sPole n r))] with x X
    field_simp [show x+sPole n r≠0 by
      have Q:=lt_of_le_of_lt (le_max_right 0 (-sPole n r)) X
      linarith]
    <;> ring
  have T:=tendsto_finsetSum (rootSet n) (fun r _=>H r)
  unfold remainder
  simpa only [sum_const,nsmul_eq_mul,mul_one,rootSet_card] using T

#print axioms response_stieltjes
#print axioms remainder_saturates
end AdS5CFT4.Localization.WilsonZeros
