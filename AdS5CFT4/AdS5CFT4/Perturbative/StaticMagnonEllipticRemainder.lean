import AdS5CFT4.Perturbative.StaticMagnonEllipticTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Remove the literal singular square-root integral from the exact K
transform. The remainder is uniformly bounded on the fixed interval;
derive its true dominated limit rather than postulating an elliptic
asymptotic. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StaticMagnon.Elliptic
open Real Set Filter MeasureTheory
open scoped Topology

def a(t:ℝ):ℝ:=Real.sqrt (1+t^2)
def b(e t:ℝ):ℝ:=Real.sqrt (e+t^2)
def corr(e t:ℝ):ℝ:= -t^2/(a t*(1+a t)*b e t)
def rem(e t:ℝ):ℝ:=w1 e t+corr e t
def lim(t:ℝ):ℝ:=1/a t-t/(a t*(1+a t))
def base(e:ℝ):ℝ:=∫t in 0..1,1/b e t

theorem a_pos(t:ℝ):0<a t:=Real.sqrt_pos.mpr (by positivity)
theorem a_ge(t:ℝ):1≤a t:=by
  unfold a
  simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤1+t^2 by nlinarith [sq_nonneg t])
theorem a_sq(t:ℝ):a t^2=1+t^2:=Real.sq_sqrt (by positivity)
theorem b_pos {e:ℝ}(P:0<e)(t:ℝ):0<b e t:=Real.sqrt_pos.mpr (by positivity)
theorem b_ge {e t:ℝ}(P:0≤e)(T:0≤t):t≤b e t:=by
  have H:=Real.sqrt_le_sqrt (show t^2≤e+t^2 by linarith)
  simpa [b,Real.sqrt_sq T] using H

theorem corr_eq {e:ℝ}(P:0<e)(t:ℝ):w2 e t-1/b e t=corr e t:=by
  have H:=a_sq t
  change 1/(a t*b e t)-1/b e t= -t^2/(a t*(1+a t)*b e t)
  nth_rw 1 [show t^2=a t^2-1 by linarith [H]]
  field_simp [(a_pos t).ne',show 1+a t≠0 by linarith [a_pos t],(b_pos P t).ne'] <;>ring

theorem corr_cont {e:ℝ}(P:0<e):Continuous (corr e):=by
  have A:Continuous a:=by unfold a;fun_prop
  have B:Continuous (b e):=by unfold b;fun_prop
  have N:Continuous (fun t:ℝ=> -t^2):=by fun_prop
  exact N.div ((A.mul (continuous_const.add A)).mul B)
    (fun t=>mul_ne_zero (mul_ne_zero (a_pos t).ne' (by linarith [a_pos t])) (b_pos P t).ne')
theorem rem_cont {e:ℝ}(P:0<e):Continuous (rem e):=(w1_cont P).add (corr_cont P)
theorem base_cont {e:ℝ}(P:0<e):Continuous (fun t=>1/b e t):=by
  have B:Continuous (b e):=by unfold b;fun_prop
  exact continuous_const.div B (fun t=>(b_pos P t).ne')

theorem K_decomp {e:ℝ}(P:0<e):K e=base e+∫t in 0..1,rem e t:=by
  change K e=base e+∫t in 0..1,w1 e t+corr e t
  rw [transform P,base,intervalIntegral.integral_add ((w1_cont P).intervalIntegrable _ _) ((corr_cont P).intervalIntegrable _ _)]
  have H:(∫t in 0..1,corr e t)=(∫t in 0..1,w2 e t)-(∫t in 0..1,1/b e t):=by
    rw [←intervalIntegral.integral_sub ((w2_cont P).intervalIntegrable _ _) ((base_cont P).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    exact (corr_eq P t).symm
  rw [H]
  ring

theorem w1_bound {e:ℝ}(P:0<e)(t:ℝ):‖w1 e t‖≤1:=by
  have A:a t≥1:=a_ge t
  have B:1≤Real.sqrt (1+e*t^2):=by
    have J:=Real.sqrt_le_sqrt (show 1≤1+e*t^2 by nlinarith [mul_nonneg P.le (sq_nonneg t)])
    simpa using J
  change ‖1/(a t*Real.sqrt (1+e*t^2))‖≤1
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr A) (sub_nonneg.mpr B)]
theorem corr_bound {e t:ℝ}(P:0<e)(T:0≤t):‖corr e t‖≤t:=by
  have A:=a_ge t
  have B:=b_ge P.le T
  have D:0<a t*(1+a t)*b e t:=mul_pos (mul_pos (a_pos t) (by linarith [a_pos t])) (b_pos P t)
  unfold corr
  rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sq_nonneg t),abs_of_pos D]
  apply (div_le_iff₀ D).mpr
  have G:1≤a t*(1+a t):=by nlinarith
  calc
    t^2≤t*b e t:=by nlinarith [mul_le_mul_of_nonneg_left B T]
    _≤t*(a t*(1+a t)*b e t):=by
      have H:=mul_le_mul_of_nonneg_right G (b_pos P t).le
      simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_left H T
theorem rem_bound {e t:ℝ}(P:0<e)(T:t∈Ioc (0:ℝ) 1):‖rem e t‖≤2:=by
  calc
    ‖rem e t‖≤‖w1 e t‖+‖corr e t‖:=norm_add_le _ _
    _≤1+t:=add_le_add (w1_bound P t) (corr_bound P T.1.le)
    _≤2:=by linarith [T.2]

theorem rem_point {t:ℝ}(T:0<t):Tendsto (fun e=>rem e t) (𝓝[>] (0:ℝ)) (𝓝 (lim t)):=by
  have H:Tendsto (fun e:ℝ=>e) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  have A:Tendsto (fun e:ℝ=>Real.sqrt (1+e*t^2)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa using ((H.mul_const (t^2)).const_add 1).sqrt
  have B:Tendsto (fun e=>b e t) (𝓝[>] (0:ℝ)) (𝓝 t):=by
    have J:=(H.add_const (t^2)).sqrt
    rw [zero_add,Real.sqrt_sq T.le] at J
    exact J
  have C:Tendsto (fun e=>w1 e t) (𝓝[>] (0:ℝ)) (𝓝 (1/a t)):=by
    have J:=A.const_mul (a t)
    have R:=J.inv₀ (mul_ne_zero (a_pos t).ne' (by norm_num:(1:ℝ)≠0))
    rw [mul_one] at R
    simpa only [w1,a,one_div] using R
  have D:Tendsto (fun e=>corr e t) (𝓝[>] (0:ℝ)) (𝓝 (-t/(a t*(1+a t)))):=by
    have N:Tendsto (fun _:ℝ=> -t^2) (𝓝[>] (0:ℝ)) (𝓝 (-t^2)):=tendsto_const_nhds
    have J:=N.div (B.const_mul (a t*(1+a t))) (mul_ne_zero
      (mul_ne_zero (a_pos t).ne' (by linarith [a_pos t])) T.ne')
    have E: -t^2/(a t*(1+a t)*t)= -t/(a t*(1+a t)):=by
      field_simp [(a_pos t).ne',show 1+a t≠0 by linarith [a_pos t],T.ne']
    rw [←E]
    exact J
  simpa [rem,lim,sub_eq_add_neg,neg_div] using C.add D

theorem rem_integral_limit:Tendsto (fun e=>∫t in 0..1,rem e t) (𝓝[>] (0:ℝ))
    (𝓝 (∫t in 0..1,lim t)):=by
  have P:∀ᶠ e:ℝ in 𝓝[>] (0:ℝ),0<e:=self_mem_nhdsWithin
  have H:=MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ:=volume.restrict (Ioc (0:ℝ) 1)) (F:=fun e t=>rem e t) (f:=lim) (fun _=> (2:ℝ))
      (P.mono (fun e he=>(rem_cont he).aestronglyMeasurable))
      (P.mono (fun e he=>(ae_restrict_mem measurableSet_Ioc).mono (fun t ht=>rem_bound he ht)))
      ((intervalIntegrable_const (a:=0) (b:=1) (c:=(2:ℝ))).1)
      ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht=>rem_point ht.1))
  simpa only [←intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)] using H

end AdS5CFT4.Perturbative.StaticMagnon.Elliptic
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Elliptic.K_decomp
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Elliptic.rem_integral_limit
