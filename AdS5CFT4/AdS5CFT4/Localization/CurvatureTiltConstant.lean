import AdS5CFT4.Localization.CurvatureTiltKernelCore
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
/-! The conditional constant in the tilted kernel is the actual
ordered Dirichlet series, not an unconditional tsum. Abel's
limit theorem and the principal logarithm determine its unique
value on the physical 0<φ<π branch. -/
noncomputable section
open Complex Real Set Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureTiltKernel

def q(φ:ℝ):ℂ:=Complex.exp ((2*φ:ℝ)*I)
lemma q_norm(φ:ℝ):‖q φ‖=1:=Complex.norm_exp_ofReal_mul_I _
lemma q_ne_one {φ:ℝ}(A:0<φ)(B:φ<π):q φ≠1:=by
  intro H
  unfold q at H
  obtain ⟨n,E⟩:=Complex.exp_eq_one_iff.mp H
  have V:=congrArg Complex.im E
  norm_num [Complex.mul_im] at V
  have W:π*(n:ℝ)=φ:=by linarith only [V]
  have P:0<(n:ℝ):=by
    by_contra! Hn
    have K:=mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le Hn
    linarith only [K,W,A]
  have N:0<n:=by exact_mod_cast P
  have U:1≤n:=by omega
  have Z:=mul_le_mul_of_nonneg_left (show (1:ℝ)≤(n:ℝ) by exact_mod_cast U) Real.pi_pos.le
  linarith only [Z,W,B]
lemma wave_pow(φ:ℝ)(n:ℕ):wave φ n=q φ^(n+1):=by
  unfold wave q p
  rw [←Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring
lemma geom_bound {φ:ℝ}(A:0<φ)(B:φ<π)(N:ℕ):
    ‖∑n∈range N,wave φ n‖≤2/‖q φ-1‖:=by
  simp_rw [wave_pow,pow_succ]
  rw [←sum_mul,geom_sum_eq (q_ne_one A B),norm_mul,norm_div,q_norm,mul_one]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have H:=norm_sub_le (q φ^N) 1
  rw [norm_pow,q_norm,one_pow,norm_one] at H
  norm_num at H
  exact H
lemma weight_antitone:Antitone (fun n:ℕ=>1/p n):=by
  intro a b H
  apply div_le_div_of_nonneg_left zero_le_one (p_pos _)
  unfold p
  exact add_le_add_left (show (a:ℝ)≤b by exact_mod_cast H) 1
lemma weight_limit:Tendsto (fun n:ℕ=>1/p n) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
def partialComplex(φ:ℝ)(N:ℕ):ℂ:=∑n∈range N,wave φ n/(p n:ℂ)

lemma actual_dirichlet {φ:ℝ}(A:0<φ)(B:φ<π):
    CauchySeq (partialComplex φ):=by
  have H:=weight_antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded
      weight_limit (geom_bound A B)
  have E:(fun N:ℕ=>∑n∈range N,(1/p n:ℝ) • wave φ n)=partialComplex φ:=by
    funext N
    unfold partialComplex
    apply sum_congr rfl
    intro n _
    rw [Algebra.smul_def]
    change ((1/p n:ℝ):ℂ)*wave φ n=_
    push_cast
    ring
  rw [E] at H
  exact H

def base(φ:ℝ):ℂ:=limUnder atTop (partialComplex φ)
lemma actual_base_limit {φ:ℝ}(A:0<φ)(B:φ<π):
    Tendsto (partialComplex φ) atTop (𝓝 (base φ)):=(actual_dirichlet A B).tendsto_limUnder
lemma log_argument_pos {φ:ℝ}(A:0<φ)(B:φ<π):0<(1-q φ).re:=by
  have E: q φ=Real.cos (2*φ)+I*Real.sin (2*φ):=by
    unfold q
    rw [Complex.exp_mul_I]
    simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,mul_comm I]
  rw [E]
  rw [Complex.sub_re,Complex.one_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  rw [Real.cos_two_mul]
  have S:=sin_pos_of_pos_of_lt_pi A B
  have H:=Real.sin_sq_add_cos_sq φ
  nlinarith [sq_pos_of_pos S]

theorem actual_base_log {φ:ℝ}(A:0<φ)(B:φ<π):
    base φ= -Complex.log (1-q φ):=by
  have H:=Complex.tendsto_tsum_powerSeries_nhdsWithin_lt (actual_base_limit A B)
  rw [tendsto_map'_iff] at H
  have HR:Tendsto (fun t:ℝ=>∑'n:ℕ,(wave φ n/(p n:ℂ))*((t:ℂ)^n)) (𝓝[<] (1:ℝ)) (𝓝 (base φ)):=H
  have J:Tendsto (fun t:ℝ=>(t:ℂ)*(∑'n:ℕ,(wave φ n/(p n:ℂ))*((t:ℂ)^n)))
      (𝓝[<] (1:ℝ)) (𝓝 (base φ)):=by
    simpa using ((Complex.continuous_ofReal.continuousAt (x:=1)).tendsto.mono_left nhdsWithin_le_nhds).mul HR
  have Near:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),0<t ∧ t<1:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with t T P
    exact ⟨P,T⟩
  have P:0<(1-q φ).re:=log_argument_pos A B
  have C:ContinuousAt (fun t:ℝ=>-Complex.log (1-(t:ℂ)*q φ)) 1:=by
    have W:Continuous (fun t:ℝ=>1-(t:ℂ)*q φ):=by fun_prop
    exact (continuousAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using P)))).neg.comp W.continuousAt
  have L:Tendsto (fun t:ℝ=>-Complex.log (1-(t:ℂ)*q φ)) (𝓝[<] (1:ℝ))
      (𝓝 (-Complex.log (1-q φ))):=by simpa using C.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique J
  apply L.congr'
  filter_upwards [Near] with t T
  have Z:‖(t:ℂ)*q φ‖<1:=by rw [norm_mul,q_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos T.1];exact T.2
  rw [←(Complex.hasSum_taylorSeries_neg_log' Z).tsum_eq,←tsum_mul_left]
  apply tsum_congr
  intro n
  rw [wave_pow,mul_pow,pow_succ (t:ℂ)]
  unfold p
  push_cast
  ring

def constant(φ:ℝ):ℂ:= -2*I*(base φ).re
lemma actual_constant_limit {φ:ℝ}(A:0<φ)(B:φ<π):
    Tendsto (fun N:ℕ=>∑n∈range N,term φ 0 n) atTop (𝓝 (constant φ)):=by
  have H:=Complex.continuous_re.continuousAt.tendsto.comp (actual_base_limit A B)
  have J:=Complex.continuous_ofReal.continuousAt.tendsto.comp H
  have K:=J.const_mul (-2*I)
  unfold constant
  apply K.congr
  intro N
  simp only [Function.comp_def,partialComplex]
  have E(n:ℕ):(wave φ n/(p n:ℂ)).re=Real.cos (2*φ*p n)/p n:=by
    rw [wave_cos_sin]
    simp only [Complex.div_re,Complex.normSq_ofReal,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,mul_zero,sub_zero,zero_div]
    field_simp [(p_pos n).ne']
  rw [Complex.re_sum]
  simp_rw [E,Complex.ofReal_sum,Finset.mul_sum,term_zero]
  apply sum_congr rfl
  intro n _
  push_cast
  ring

theorem actual_constant_value {φ:ℝ}(A:0<φ)(B:φ<π):
    constant φ=2*I*(Real.log (2*Real.sin φ):ℂ):=by
  unfold constant
  rw [actual_base_log A B,Complex.neg_re,Complex.log_re,norm_sub_rev]
  have E:‖q φ-1‖=2*Real.sin φ:=by
    unfold q
    rw [mul_comm ((2*φ:ℝ):ℂ) I,Complex.norm_exp_I_mul_ofReal_sub_one,show 2*φ/2=φ by ring,
      Real.norm_eq_abs,abs_of_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi A B))]
  rw [E]
  push_cast
  ring

#print axioms actual_base_log
#print axioms actual_constant_limit
end AdS5CFT4.Localization.CurvatureTiltKernel
