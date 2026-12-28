import AdS5CFT4.SUSY.LongAtomic2222

/-! Actual singlet scalar 2222 long block at its first
double semishort wall Δ=2. The shifted bosonic block is Δ_b=6,
so both Gauss denominator parameters are positive (6 and 4).
The radial boundary coefficient is established at the wall
itself, not drawn from a formal division by the null norm. -/
noncomputable section
namespace AdS5CFT4.SUSY.Long2222
open Blocks Filter
open scoped Topology ENNReal

lemma scalar_threshold_regular:
 Regular (2*high (2+4:ℂ) 0)∧Regular (2*low (2+4:ℂ) 0):=by
 constructor <;>intro n hn <;>apply_fun Complex.re at hn <;>
 norm_num [high,low,div_eq_mul_inv,Complex.mul_re,Complex.add_re,Complex.sub_re] at hn <;>
 linarith [show 0≤(n:ℝ) by positivity]

theorem scalar_threshold_atomic_radial{x y:ℂ}(hx:x≠0)(hy:y≠0)(hxy:x≠y):
 Tendsto (fun t:ℝ=>atomic 2 0 ((t:ℂ)*x) ((t:ℂ)*y)/(t:ℂ)^2)
  (𝓝[>] 0) (𝓝 (x*y)):=by
 obtain ⟨H,L⟩:=scalar_threshold_regular
 have A:=radial_OPE (a:=0) (b:=0) (Δ:=(2+4:ℂ)) (ℓ:=0)
  hx hy hxy H L
 have B:=A.div_const ((x*y)^2)
 have lo:low (2+4:ℂ) 0=2:=by norm_num [low]
 simp only [Nat.cast_zero] at B
 rw [lo,show angular 0 x y=1 by simp [angular],mul_one,
   show x^(2:ℂ)=x^2 by norm_cast,show y^(2:ℂ)=y^2 by norm_cast,
   show x*y*x^2*y^2/(x*y)^2=x*y by field_simp [hx,hy] <;>ring] at B
 apply B.congr'
 filter_upwards [self_mem_nhdsWithin] with t ht
 have htr:0<t:=ht
 have hn:(t:ℂ)≠0:=by exact_mod_cast htr.ne'
 unfold atomic
 norm_num [Complex.cpow_natCast]
 field_simp [hn,hx,hy] <;>ring

/-- On the real separated radial slice the real part has the
same physical leading coefficient. -/
theorem scalar_threshold_real_radial{x y:ℝ}(hx:x≠0)(hy:y≠0)(hxy:x≠y):
 Tendsto (fun t:ℝ=>(atomic 2 0 ((t*x:ℝ):ℂ) ((t*y:ℝ):ℂ)).re/t^2)
  (𝓝[>] 0) (𝓝 (x*y)):=by
 have X:(x:ℂ)≠0:=by exact_mod_cast hx
 have Y:(y:ℂ)≠0:=by exact_mod_cast hy
 have XY:(x:ℂ)≠(y:ℂ):=by exact_mod_cast hxy
 have H:=scalar_threshold_atomic_radial X Y XY
 have E:=Complex.continuous_re.continuousAt.tendsto.comp H
 simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at E
 apply E.congr'
 filter_upwards [self_mem_nhdsWithin] with t ht
 have P:(t:ℂ)^2=((t^2:ℝ):ℂ):=by push_cast;rfl
 change (atomic 2 0 ((t:ℂ)*(x:ℂ)) ((t:ℂ)*(y:ℂ))/(t:ℂ)^2).re=_
 rw [P,Complex.div_ofReal_re]
 push_cast;rfl

#print axioms scalar_threshold_regular
#print axioms scalar_threshold_atomic_radial
#print axioms scalar_threshold_real_radial
end AdS5CFT4.SUSY.Long2222
