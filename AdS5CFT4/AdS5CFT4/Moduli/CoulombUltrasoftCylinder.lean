import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Actual ultrasoft cylinder integral in Caron-Huot--Henn,
arXiv:1408.0296v2 Eq.(15), at the leading integer Regge value
λ/(4πδ)=n. Physical resummed kernel input; independently integrate
and cancel its UV cutoff, including the harmonic-number constant.
No all-diagram resummation or higher-order remainder estimate. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombUltrasoft
open Real Filter Set MeasureTheory
open scoped Topology BigOperators

def ray (t:ℝ):ℝ:=exp (-t)
def poly : ℕ→ℝ→ℝ
 | 0,_=>0
 | n+1,x=>poly n x+x^(n+1)/((n:ℝ)+1)
def hnum (n:ℕ):ℝ:=poly n 1
def step (n:ℕ)(t:ℝ):ℝ:=2*(log (1-ray t)+poly n (ray t))
def tail : ℕ→ℝ→ℝ
 | 0, _ => 0
 | n+1, t => tail n t+step n t
def kernel (n:ℕ)(t:ℝ):ℝ:=2*ray t*(ray t^n-1)/(1-ray t)^2
def original (n:ℕ)(t:ℝ):ℝ:=(exp (-(n:ℝ)*t)-1)/(cosh t-1)

theorem ray_jet(t:ℝ):HasDerivAt ray (-(ray t)) t:=by
 convert ((hasDerivAt_id t).neg.exp) using 1 <;> first | rfl | (simp [ray])
lemma ray_pos(t:ℝ):0<ray t:=exp_pos _
lemma ray_lt_one {t:ℝ}(tp:0<t):ray t<1:=exp_lt_one_iff.mpr (neg_lt_zero.mpr tp)
lemma gap_pos {t:ℝ}(tp:0<t):0<1-ray t:=sub_pos.mpr (ray_lt_one tp)

theorem actual_original (n:ℕ){t:ℝ}(tp:0<t):original n t=kernel n t:=by
 have A:exp t=(ray t)⁻¹:=by simp [ray,Real.exp_neg]
 have P:ray t^n=exp (-(n:ℝ)*t):=by
   unfold ray
   rw [←Real.exp_nat_mul]
   congr 1;ring
 have C:cosh t-1=(1-ray t)^2/(2*ray t):=by
   rw [Real.cosh_eq,A,show exp (-t)=ray t from rfl]
   field_simp [(ray_pos t).ne'] <;> ring
 unfold original kernel
 rw [←P,C]
 field_simp [(ray_pos t).ne',(gap_pos tp).ne'] <;> ring

lemma summand_jet(n:ℕ)(t:ℝ):
 HasDerivAt (fun s=>ray s^(n+1)/((n:ℝ)+1)) (-(ray t^(n+1))) t:=by
 have J:=((ray_jet t).pow (n+1)).div_const ((n:ℝ)+1)
 apply J.congr_deriv
 simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
 rw [pow_succ]
 field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring

theorem step_jet(n:ℕ){t:ℝ}(tp:0<t):
 HasDerivAt (step n) (2*ray t^(n+1)/(1-ray t)) t:=by
 induction n with
 |zero=>
   have L:=((hasDerivAt_const t (1:ℝ)).sub (ray_jet t)).log (gap_pos tp).ne'
   have B:HasDerivAt (step 0) (2*(ray t/(1-ray t))) t:=by
     convert L.const_mul 2 using 1 <;> first | (funext s; simp [step,poly]) | (simp <;>ring)
   convert B using 1 <;> simp <;> ring
 |succ n ih=>
   have E:step (n+1)=fun s=>step n s+2*(ray s^(n+1)/((n:ℝ)+1)):=by
     funext s;simp only [step,poly];ring
   rw [E]
   apply (ih.add ((summand_jet n t).const_mul 2)).congr_deriv
   simp only [Nat.succ_eq_add_one,pow_succ]
   field_simp [(gap_pos tp).ne'] <;> ring

theorem tail_jet(n:ℕ){t:ℝ}(tp:0<t):HasDerivAt (tail n) (-(kernel n t)) t:=by
 induction n with
 |zero=>simpa [tail,kernel] using hasDerivAt_const t (0:ℝ)
 |succ n ih=>
   change HasDerivAt (fun s=>tail n s+step n s) (-(kernel (n+1) t)) t
   apply (ih.add (step_jet n tp)).congr_deriv
   simp only [kernel,pow_succ]
   field_simp [(gap_pos tp).ne'] <;> ring

lemma poly_cont(n:ℕ):Continuous (poly n):=by
 induction n with
 |zero=>exact continuous_const
 |succ n ih=>
   change Continuous (fun x=>poly n x+x^(n+1)/((n:ℝ)+1))
   exact ih.add ((continuous_id.pow _).div_const _)
lemma poly_zero(n:ℕ):poly n 0=0:=by
 induction n with
 |zero=>rfl
 |succ n ih=>simp [poly,ih]
lemma hnum_succ(n:ℕ):hnum (n+1)=hnum n+1/((n:ℝ)+1):=by simp [hnum,poly]
lemma actual_harmonic(n:ℕ):hnum n=∑k∈Finset.range n,(1:ℝ)/((k:ℝ)+1):=by
 induction n with
 |zero=>simp [hnum,poly]
 |succ n ih=>rw [hnum_succ,Finset.sum_range_succ,ih]

lemma ray_top:Tendsto ray atTop (𝓝 0):=tendsto_exp_neg_atTop_nhds_zero
lemma step_top(n:ℕ):Tendsto (step n) atTop (𝓝 0):=by
 have R:Tendsto (fun t=>1-ray t) atTop (𝓝 (1:ℝ)):=by simpa using ray_top.const_sub 1
 have L:=(Real.continuousAt_log one_ne_zero).tendsto.comp R
 have P:=(poly_cont n).continuousAt.tendsto.comp ray_top
 rw [poly_zero] at P
 rw [Real.log_one] at L
 change Tendsto (fun t=>2*(log (1-ray t)+poly n (ray t))) atTop (𝓝 0)
 simpa [Function.comp_def] using (L.add P).const_mul 2
lemma tail_top(n:ℕ):Tendsto (tail n) atTop (𝓝 0):=by
 induction n with
 |zero=>exact tendsto_const_nhds
 |succ n ih=>simpa [tail] using ih.add (step_top n)
lemma kernel_nonpos(n:ℕ){t:ℝ}(tp:0<t):kernel n t≤0:=by
 unfold kernel
 apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
 exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ray_pos t]) (sub_nonpos.mpr (pow_le_one₀ (ray_pos t).le (ray_lt_one tp).le))

def integralCut(n:ℕ)(ε:ℝ):ℝ:=∫t in Ioi ε,original n t

theorem actual_cut_integral(n:ℕ){ε:ℝ}(ep:0<ε):
 IntegrableOn (original n) (Ioi ε) ∧ integralCut n ε=tail n ε:=by
 have D:∀t∈Ici ε,HasDerivAt (tail n) (-(kernel n t)) t:=
   fun t ht=>tail_jet n (ep.trans_le ht)
 have P:∀t∈Ioi ε,0≤-(kernel n t):=fun t ht=>neg_nonneg.mpr (kernel_nonpos n (ep.trans ht))
 have I:=integrableOn_Ioi_deriv_of_nonneg' D P (tail_top n)
 have K:IntegrableOn (kernel n) (Ioi ε):=integrable_neg_iff.mp I
 have eq:∀t∈Ioi ε,original n t=kernel n t:=fun t ht=>actual_original n (ep.trans ht)
 constructor
 · exact (integrableOn_congr_fun eq measurableSet_Ioi).mpr K
 · have H:=integral_Ioi_of_hasDerivAt_of_nonneg' D P (tail_top n)
   rw [integral_neg] at H
   unfold integralCut
   rw [setIntegral_congr_fun measurableSet_Ioi eq]
   linarith

lemma ratio_one:Tendsto (fun t:ℝ=>(1-ray t)/t) (𝓝[>] 0) (𝓝 1):=by
 have D:HasDerivAt (fun t:ℝ=>1-ray t) 1 0:=by
   convert (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (ray_jet 0) using 1 <;> first | rfl | (simp [ray])
 simpa [ray,div_eq_mul_inv,mul_comm] using D.tendsto_slope_zero_right
lemma ren_step(n:ℕ):Tendsto (fun t=>step n t-2*log t) (𝓝[>] 0) (𝓝 (2*hnum n)):=by
 have A:Tendsto ray (𝓝[>] 0) (𝓝 1):=by
   simpa [ray] using (ray_jet 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 have L:=(Real.continuousAt_log one_ne_zero).tendsto.comp ratio_one
 have P:=(poly_cont n).continuousAt.tendsto.comp A
 have H:=(L.add P).const_mul 2
 simp only [Real.log_one,zero_add] at H
 change Tendsto _ _ (𝓝 (2*hnum n)) at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with t (tp:0<t)
 change 2*(log ((1-ray t)/t)+poly n (ray t))=_
 rw [Real.log_div (gap_pos tp).ne' tp.ne']
 unfold step;ring

theorem actual_ren_tail(n:ℕ):
 Tendsto (fun t=>tail n t-2*(n:ℝ)*log t) (𝓝[>] 0) (𝓝 (2*(n:ℝ)*(hnum n-1))):=by
 induction n with
 |zero=>simpa [tail] using (tendsto_const_nhds: Tendsto (fun _:ℝ=>(0:ℝ)) (𝓝[>] 0) (𝓝 0))
 |succ n ih=>
   have H:=ih.add (ren_step n)
   rw [show 2*(n:ℝ)*(hnum n-1)+2*hnum n=2*((n+1:ℕ):ℝ)*(hnum (n+1)-1) by
      rw [hnum_succ,Nat.cast_succ];field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring] at H
   apply H.congr'
   filter_upwards [] with t
   simp only [tail,Nat.cast_succ]
   ring

theorem actual_regulated_constant(n:ℕ):
 Tendsto (fun ε=>integralCut n ε-2*(n:ℝ)*log ε) (𝓝[>] 0) (𝓝 (2*(n:ℝ)*(hnum n-1))):=by
 apply (actual_ren_tail n).congr'
 filter_upwards [self_mem_nhdsWithin] with ε (ep:0<ε)
 rw [(actual_cut_integral n ep).2]

/-- Original Eq.(15) at its leading n=λ/(4πδ) integer. Physical
resummed cusp expression, not all higher-order terms. -/
def cuspCut(n:ℕ)(lam δ ε:ℝ):ℝ:= -lam/(4*π*δ)*(1-δ/π)+
   lam^2/(8*π^3*δ)*log (ε/(2*δ))-lam/(4*π^2)*integralCut n ε

theorem actual_uv_cancellation(n:ℕ){lam δ:ℝ}(dp:0<δ)(D:lam=4*π*(n:ℝ)*δ):
 Tendsto (cuspCut n lam δ) (𝓝[>] 0)
 (𝓝 (-lam/(4*π*δ)*(1-δ/π)-lam*(n:ℝ)/(2*π^2)*(log (2*δ)+hnum n-1))):=by
 let c:ℝ:= -lam/(4*π*δ)*(1-δ/π)-lam*(n:ℝ)/(2*π^2)*log (2*δ)
 have K:lam^2/(8*π^3*δ)=lam*(n:ℝ)/(2*π^2):=by
   rw [D];field_simp [Real.pi_ne_zero,dp.ne'] <;> ring
 have H:=((actual_regulated_constant n).const_mul (-lam/(4*π^2))).const_add c
 rw [show c + -lam/(4*π^2)*(2*(n:ℝ)*(hnum n-1))=
    -lam/(4*π*δ)*(1-δ/π)-lam*(n:ℝ)/(2*π^2)*(log (2*δ)+hnum n-1) by
      unfold c;ring] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with ε (ep:0<ε)
 unfold cuspCut c
 rw [K,Real.log_div ep.ne' (by positivity:2*δ≠0)]
 ring

#print axioms actual_original
#print axioms actual_cut_integral
#print axioms actual_harmonic
#print axioms actual_regulated_constant
#print axioms actual_uv_cancellation
end AdS5CFT4.Moduli.CoulombUltrasoft
