import AdS5CFT4.Perturbative.TwistTwoEulerRows
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ZetaValues
/-! # Uniform control of the harmonic-log enhanced tail
The two-loop twist-two formula multiplies a converging harmonic sum by
H (S)→∞. A pointwise argument is insufficient; the positive tail at
even spin S=2N is really bounded by 1/N, and H (2N)/N→0. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwo
open Real Filter Finset Asymptotics
open scoped Topology BigOperators

def hsum (p n:ℕ):ℝ:=∑k∈range n,1/(pos k)^p
def alt (p n:ℕ):ℝ:=∑k∈range n,chi k/(pos k)^p
def nested (n:ℕ):ℝ:=∑k∈range n,chi k*H (k+1)/(pos k)^2

theorem powers_summable {p:ℕ}(P:1<p):
    Summable (fun n:ℕ=>1/(pos n)^p):=by
  simpa only [pos,Nat.cast_add,Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr P)

theorem basel :Z 2=π^2/6:=by
  unfold Z
  have E:HasSum (fun n:ℕ=>1/(pos n)^2) (π^2/6):=by
    simpa [pos] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  exact E.tsum_eq

theorem even_spin_projection(n:ℕ):
    hsum 2 (2*n)+alt 2 (2*n)=(1/2)*hsum 2 n:=by
  induction n with
  | zero=>simp [hsum,alt]
  | succ n IH =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [hsum,alt,sum_range_succ] at IH ⊢
    have E:chi (2*n)= -1:=by unfold chi;rw [pow_succ,pow_mul];norm_num
    have O:chi (2*n+1)=1:=by unfold chi;rw [show 2*n+1+1=2*(n+1) by omega,pow_mul];norm_num
    rw [E,O,show pos (2*n+1)=2*pos n by unfold pos;push_cast;ring]
    linear_combination (norm := skip) IH
    field_simp [(pos_pos n).ne',(pos_pos (2*n)).ne'] <;>ring

theorem square_tail (n:ℕ) (N:0<n):
    0≤Z 2-hsum 2 n∧Z 2-hsum 2 n≤1/(n:ℝ):=by
  have S:=powers_summable (p:=2) (by decide)
  have R:Z 2=hsum 2 n+∑'k:ℕ,1/(pos (n+k))^2:=by
    unfold Z hsum
    simpa [Nat.add_comm] using (S.sum_add_tsum_nat_add n).symm
  rw [R]
  have T:∀k:ℕ,1/(pos (n+k))^2≤1/((n+k:ℕ):ℝ)-1/pos (n+k):=by
    intro k
    have P:0<((n+k:ℕ):ℝ):=by exact_mod_cast (by omega:0<n+k)
    unfold pos
    field_simp (disch:=positivity) <;>nlinarith
  have F:∀k:ℕ,0≤1/((n+k:ℕ):ℝ)-1/pos (n+k):=fun k=>(by unfold pos;positivity:0≤1/(pos (n+k))^2).trans (T k)
  have A:HasSum (fun k=>1/((n+k:ℕ):ℝ)-1/pos (n+k)) (1/(n:ℝ)):=by
    apply (hasSum_iff_tendsto_nat_of_nonneg F _).2
    have E(k:ℕ): (∑j∈range k,(1/((n+j:ℕ):ℝ)-1/pos (n+j)))=
        1/(n:ℝ)-1/((n+k:ℕ):ℝ):=by
      induction k with
      | zero=>simp
      | succ k IH =>
        rw [sum_range_succ,IH]
        unfold pos
        push_cast
        ring
    have Q:Tendsto (fun k:ℕ=>1/((n+k:ℕ):ℝ)) atTop (𝓝 0):=by
      simpa [one_div,Function.comp_def,Nat.add_comm] using tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat n))
    have K:=Q.const_sub (1/(n:ℝ))
    rw [sub_zero] at K
    exact K.congr (fun k=>(E k).symm)
  have B:Summable (fun k:ℕ=>1/(pos (n+k))^2):=
    S.comp_injective (i:=fun k:ℕ=>n+k) (by intro a b h;change n+a=n+b at h;omega)
  constructor
  · rw [add_sub_cancel_left]
    exact tsum_nonneg (fun k=>by unfold pos;positivity)
  · rw [add_sub_cancel_left,←A.tsum_eq]
    exact B.tsum_le_tsum T A.summable

theorem H_eq(n:ℕ):H n=(harmonic n:ℝ):=by
  unfold H harmonic
  push_cast
  simp [pos,one_div]

theorem H_log_limit:Tendsto (fun n:ℕ=>H n-Real.log n) atTop (𝓝 Real.eulerMascheroniConstant):=by
  simp_rw [H_eq]
  exact Real.tendsto_harmonic_sub_log

theorem H_sublinear:Tendsto (fun n:ℕ=>H n/(n:ℝ)) atTop (𝓝 0):=by
  have L: Tendsto (fun n:ℕ=>Real.log n/(n:ℝ)) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have V:=H_log_limit.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [mul_zero] at V
  have W:=V.add L
  rw [zero_add] at W
  exact W.congr (fun n=>by change (H n-log n)*(n:ℝ)⁻¹+log n/(n:ℝ)=H n/(n:ℝ);ring)

theorem enhanced_tail:Tendsto (fun n:ℕ=>H (2*n)*(hsum 2 n-Z 2)) atTop (𝓝 0):=by
  have U:=H_sublinear.comp (show Tendsto (fun n:ℕ=>2*n) atTop atTop by
    exact tendsto_atTop_mono (fun n=>by change n≤2*n;omega) tendsto_id)
  have V:=U.const_mul 2
  rw [mul_zero] at V
  have W:Tendsto (fun n:ℕ=>H (2*n)/(n:ℝ)) atTop (𝓝 0):=by
    apply V.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
    change 2*(H (2*n)/((2*n:ℕ):ℝ))=H (2*n)/(n:ℝ)
    push_cast
    field_simp (disch:=positivity)
  apply (tendsto_zero_iff_abs_tendsto_zero (fun n:ℕ=>H (2*n)*(hsum 2 n-Z 2))).2
  change Tendsto (fun n:ℕ=>|H (2*n)*(hsum 2 n-Z 2)|) atTop (𝓝 0)
  apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ W
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
  have H0:0≤H (2*n):=sum_nonneg (fun k _=>by unfold pos;positivity)
  rw [abs_mul,abs_of_nonneg H0,abs_of_nonpos (by linarith [(square_tail n N).1])]
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by rw [←one_div];linarith [(square_tail n N).2]) H0

end AdS5CFT4.Perturbative.TwistTwo
#print axioms AdS5CFT4.Perturbative.TwistTwo.enhanced_tail
