import AdS5CFT4.Moduli.D3NearBounds

/-! A uniform bound on the derivative at the D3 inversion circle.
It comes from integrating the actual Cauchy equation for v/r³;
no assumption of regular matching derivatives at both ends is needed. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Near
open Complex Real Set MeasureTheory
open scoped Topology
theorem slope_FTC {a x:ℝ} (D:Data a)(hx:0<x)(le:x≤1):
    D.v x/(x:ℂ)^3=D.v 1+(∫t in x..1, (V a t:ℂ)*D.g t/(t:ℂ)^3) :=by
  let F(t:ℝ):ℂ:=D.v t/(t:ℂ)^3
  have der (t:ℝ)(ht:0<t):
      HasDerivAt F (-((V a t:ℂ)*D.g t/(t:ℂ)^3)) t :=by
    have nz:(t:ℂ)≠0:=by exact_mod_cast ht.ne'
    have pow:=((hasDerivAt_id t).fun_pow 3).ofReal_comp
    have dv:=(D.dd t ht).div pow (by simpa using pow_ne_zero 3 nz)
    convert dv using 1 <;> first | (funext u; simp [F]) | (simp;field_simp <;> ring)
  have cg:ContinuousOn D.g (uIcc x 1):=fun t ht↦(D.d t (hx.trans_le ((uIcc_of_le le) ▸ ht).1)).continuousAt.continuousWithinAt
  have ck:ContinuousOn (fun t:ℝ↦ (V a t:ℂ)/(t:ℂ)^3) (uIcc x 1):=by
    intro t h;have ht:0<t:=hx.trans_le ((uIcc_of_le le) ▸ h).1
    apply ContinuousAt.continuousWithinAt;unfold V; fun_prop (disch:=positivity)
  have ci:IntervalIntegrable (fun t:ℝ↦-((V a t:ℂ)*D.g t/(t:ℂ)^3)) volume x 1 :=by
    have eff : (fun t:ℝ↦-((V a t:ℂ)*D.g t/(t:ℂ)^3)) = -((fun t:ℝ↦ (V a t:ℂ)/(t:ℂ)^3)*D.g) :=by funext t; dsimp;ring
    rw [eff];exact ((ck.mul cg).neg).intervalIntegrable
  have cf:ContinuousOn F (Icc x 1):=fun t ht↦(der t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le le cf
    (fun t ht↦der t (hx.trans ht.1)) ci
  rw [intervalIntegral.integral_neg] at e
  simp only [F,Complex.ofReal_one,one_pow,div_one] at e
  linear_combination e

theorem crossover_slope {a:ℝ}(D:Data a)(ha:0<a)(h:a≤1):
    ‖(a:ℂ)*D.v a‖≤a^4*‖D.v 1‖+2*a*(2*‖D.g 1‖+‖D.v 1‖/2) :=by
  let M:=2*‖D.g 1‖+‖D.v 1‖/2
  have Mpos:0≤M:=by dsimp [M]; positivity
  have bnd(t:ℝ)(ht:t∈uIoc a 1):‖(V a t:ℂ)*D.g t/(t:ℂ)^3‖≤2*M/a^3 :=by
    rw [uIoc_of_le h] at ht
    have tp:=ha.trans ht.1
    have v:=V_bound ha ht.1.le
    have m:=uniform_at_crossover D ha h t ⟨ht.1.le,ht.2⟩
    simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg v.1,abs_of_pos tp]
    exact div_le_div₀ (by positivity) (mul_le_mul v.2 m (norm_nonneg _) (by norm_num))
      (by positivity) (by gcongr;exact ht.1.le)
  have i:=intervalIntegral.norm_integral_le_of_norm_le_const bnd
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at i
  have i' : ‖∫t in a..1,(V a t:ℂ)*D.g t/(t:ℂ)^3‖≤2*M/a^3 :=
    i.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have ft:=slope_FTC D ha h
  have c:‖D.v a‖/a^3≤‖D.v 1‖+2*M/a^3 :=by
    have fc:=congrArg norm ft
    simp only [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at fc
    rw [fc];exact (norm_add_le _ _).trans (add_le_add (le_refl _) i')
  have tmp:‖D.v a‖≤(‖D.v 1‖+2*M/a^3)*a^3 :=(div_le_iff₀ (by positivity)).mp c
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  apply (mul_le_mul_of_nonneg_left tmp ha.le).trans_eq
  dsimp [M];field_simp <;> ring

#print axioms crossover_slope
end AdS5CFT4.Moduli.Absorb.Near
