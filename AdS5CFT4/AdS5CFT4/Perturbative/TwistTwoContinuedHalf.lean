import AdS5CFT4.Perturbative.TwistTwoContinuedH1
import Mathlib.Analysis.Normed.Group.Tannery
/-! # The actual even-signature continuation of S_p+S_{−p}
At S=−1+w, the positive half-integer tail gives the even branch
2^{1-p}(ζ_p−Σ(n+1/2+w/2)^{-p}). Derive the needed limits by genuine
series domination and exact even/odd p-series splitting. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwo
open Real Filter Set
open scoped Topology BigOperators

def half(n:ℕ):ℝ:=n+1/2
def halfTerm(p:ℕ)(w:ℝ)(n:ℕ):ℝ:=1/(half n+w/2)^p
def comb2(w:ℝ):ℝ:=(1/2)*(Z 2-∑'n,halfTerm 2 w n)
def comb3(w:ℝ):ℝ:=(1/4)*(Z 3-∑'n,halfTerm 3 w n)
theorem half_pos(n:ℕ):0<half n:=by unfold half;positivity

theorem pow_even_scale(p n:ℕ):1/pos (2*n+1)^p=(1/(2:ℝ)^p)*(1/pos n^p):=by
  rw [show pos (2*n+1)=2*pos n by unfold pos;push_cast;ring,mul_pow]
  ring
theorem half_shape(p n:ℕ):halfTerm p 0 n=2^p*(1/pos (2*n)^p):=by
  have H:pos (2*n)=2*half n:=by unfold pos half;push_cast;ring
  unfold halfTerm
  rw [zero_div,add_zero,H,mul_pow]
  field_simp [(half_pos n).ne']

theorem half_summable {p:ℕ}(P:1<p):Summable (halfTerm p 0):=by
  have S:=powers_summable P
  have E:=S.comp_injective (i:=fun n:ℕ=>2*n) (fun a b h=>by dsimp at h;omega)
  exact (E.mul_left ((2:ℝ)^p)).congr (fun n=>(half_shape p n).symm)
theorem half_sum {p:ℕ}(P:1<p):
    (∑'n,halfTerm p 0 n)=(2^p-1)*Z p:=by
  have A:=parity_split (fun n:ℕ=>1/pos n^p) (powers_summable P)
  change Z p=(∑'n,1/pos (2*n)^p)+(∑'n,1/pos (2*n+1)^p) at A
  rw [tsum_congr (pow_even_scale p),tsum_mul_left] at A
  change Z p=(∑'n,1/pos (2*n)^p)+(1/(2:ℝ)^p)*Z p at A
  simp_rw [half_shape,tsum_mul_left]
  have E:(2:ℝ)^p*(Z p-(1/(2:ℝ)^p)*Z p)=(2^p-1)*Z p:=by field_simp (disch:=positivity) <;>ring
  rw [show (∑'n:ℕ,1/pos (2*n)^p)=Z p-(1/(2:ℝ)^p)*Z p by linarith [A]]
  exact E

theorem halfTerm_bound {w:ℝ}(W:0≤w)(p n:ℕ):
    0≤halfTerm p w n∧halfTerm p w n≤halfTerm p 0 n:=by
  have P:=half_pos n
  unfold halfTerm
  rw [zero_div,add_zero]
  constructor
  · positivity
  · apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ P.le (by linarith) _

theorem halfTail_limit {p:ℕ}(P:1<p):
    Tendsto (fun w:ℝ=>∑'n,halfTerm p w n) nearZero (𝓝 ((2^p-1)*Z p)):=by
  rw [←half_sum P]
  apply tendsto_tsum_of_dominated_convergence (half_summable P)
  · intro n
    have A:ContinuousAt (fun w:ℝ=>halfTerm p w n) 0:=by
      unfold halfTerm
      fun_prop (disch:=have :=half_pos n;positivity)
    exact A.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [pos_near] with w W n
    rw [Real.norm_of_nonneg (halfTerm_bound W.le p n).1]
    exact (halfTerm_bound W.le p n).2

theorem comb2_limit:Tendsto comb2 nearZero (𝓝 (-Z 2)):=by
  unfold comb2
  have S:=((halfTail_limit (p:=2) (by decide)).const_sub (Z 2)).const_mul (1/2)
  convert S using 1 <;>norm_num <;>ring

theorem comb3_limit:Tendsto comb3 nearZero (𝓝 (-(3/2)*Z 3)):=by
  unfold comb3
  have S:=((halfTail_limit (p:=3) (by decide)).const_sub (Z 3)).const_mul (1/4)
  convert S using 1 <;>norm_num <;>ring

-- The actual divided difference, after canceling the common factor w.
def halfDiff(w:ℝ)(n:ℕ):ℝ:=(2*half n+w/2)/(4*half n^2*(half n+w/2)^2)

theorem halfDiff_identity {w:ℝ}(W:0<w)(n:ℕ):
    ((1/2)*(halfTerm 2 0 n-halfTerm 2 w n))/w=halfDiff w n:=by
  have P:=half_pos n
  unfold halfTerm halfDiff
  rw [zero_div,add_zero]
  field_simp (disch:=positivity) <;>ring

theorem halfDiff_bound {w:ℝ}(W:0≤w)(n:ℕ):
    0≤halfDiff w n∧halfDiff w n≤(1/2)*halfTerm 3 0 n:=by
  have P:=half_pos n
  unfold halfDiff halfTerm
  rw [zero_div,add_zero]
  constructor
  · positivity
  · have Q:0<half n+w/2:=by positivity
    field_simp (disch:=positivity)
    nlinarith [mul_nonneg P.le W,sq_nonneg w]

theorem comb2_first:Tendsto (fun w:ℝ=>(comb2 w+Z 2)/w) nearZero (𝓝 ((7/2)*Z 3)):=by
  have F:Summable (fun n=>((1/2):ℝ)*halfTerm 3 0 n):=(half_summable (p:=3) (by decide)).mul_left _
  have S:Tendsto (fun w:ℝ=>∑'n,halfDiff w n) nearZero (𝓝 (∑'n,((1/2):ℝ)*halfTerm 3 0 n)):=by
    apply tendsto_tsum_of_dominated_convergence F
    · intro n
      have P:=half_pos n
      have C:ContinuousAt (fun w:ℝ=>halfDiff w n) 0:=by unfold halfDiff;fun_prop (disch:=positivity)
      have E:halfDiff 0 n=(1/2)*halfTerm 3 0 n:=by unfold halfDiff halfTerm;ring_nf;field_simp [P.ne']
      rw [←E]
      exact C.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [pos_near] with w W n
      rw [Real.norm_of_nonneg (halfDiff_bound W.le n).1]
      exact (halfDiff_bound W.le n).2
  rw [tsum_mul_left,half_sum (p:=3) (by decide),show (1/2:ℝ)*((2^3-1)*Z 3)=(7/2)*Z 3 by ring] at S
  apply S.congr'
  filter_upwards [pos_near] with w W
  have P:=half_summable (p:=2) (by decide)
  have Q:Summable (halfTerm 2 w):=P.of_nonneg_of_le
    (fun n=>(halfTerm_bound W.le 2 n).1) (fun n=>(halfTerm_bound W.le 2 n).2)
  unfold comb2
  rw [show (1/2:ℝ)*(Z 2-∑'n,halfTerm 2 w n)+Z 2=
      (1/2)*((∑'n,halfTerm 2 0 n)-∑'n,halfTerm 2 w n) by
      rw [half_sum (p:=2) (by decide)];ring,←P.tsum_sub Q,←tsum_mul_left,←tsum_div_const]
  apply tsum_congr
  intro n
  exact (halfDiff_identity W n).symm

end AdS5CFT4.Perturbative.TwistTwo
#print axioms AdS5CFT4.Perturbative.TwistTwo.comb2_first
