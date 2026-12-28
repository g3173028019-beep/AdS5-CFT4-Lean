import AdS5CFT4.Gauge.HotShearRadial

/-! # Exact absorptive invariant for the constructed incoming shear wave

At pure imaginary s, the real form of f̄P is radially constant. This proves
that one need not interchange the UV and ω→0 limits or assign values to
the divergent real contact terms in the cutoff response. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearVolterra
open Real Set Filter MeasureTheory Complex
open scoped Topology BigOperators Interval

def fourier (α : ℝ) : ℂ := -Complex.I*(α:ℂ)
def absorptive (s : ℂ) (x : ℝ) :=
  (profile s x).re*(P s x).re+(profile s x).im*(P s x).im

private theorem two_real_rows {a b α : ℝ} {w f j : ℂ} (hα : α≠0)
    (E : (a:ℂ)*w = fourier α*(f-(b:ℂ)*j)) :
    b*(w.re*j.re+w.im*j.im) = w.re*f.re+w.im*f.im := by
  have r := congrArg Complex.re E
  have q := congrArg Complex.im E
  simp [fourier,Complex.mul_re,Complex.mul_im] at r q
  apply mul_left_cancel₀ hα
  linear_combination w.im*r-w.re*q

private theorem abs_deriv {α : ℝ} (hα : α≠0) (small : ‖fourier α‖<1/4)
    {x : ℝ} (hx : 0<x) (hx1 : x≤1) : HasDerivAt (absorptive (fourier α)) 0 x := by
  let s := fourier α
  let w := liftSlope s x
  let f := profile s x
  let j := P s x
  have D := profile_deriv s x
  have Q := momentum_deriv s hx hx1
  have dre : HasDerivAt (fun t => (profile s t).re) w.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x D
  have dim : HasDerivAt (fun t => (profile s t).im) w.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x D
  have pre : HasDerivAt (fun t => (P s t).re) (-(g s x)).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x Q
  have pim : HasDerivAt (fun t => (P s t).im) (-(g s x)).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x Q
  have e : (((1-x^4:ℝ):ℂ))*w = fourier α*(f-((x^3:ℝ):ℂ)*j) := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,w,s,f,j] using
      momentum_relation small hx hx1
  have balance := two_real_rows hα e
  apply ((dre.fun_mul pre).fun_add (dim.fun_mul pim)).congr_deriv
  have gre : (g s x).re = w.re/x^3 := by simp [g,w,←Complex.ofReal_pow]
  have gim : (g s x).im = w.im/x^3 := by simp [g,w,←Complex.ofReal_pow]
  change w.re*j.re+f.re*(-g s x).re+(w.im*j.im+f.im*(-g s x).im)=0
  simp only [Complex.neg_re,Complex.neg_im,gre,gim]
  field_simp [hx.ne']; linear_combination balance

theorem exact_absorption {α : ℝ} (hα : α≠0) (small : ‖fourier α‖<1/4)
    {x : ℝ} (hx : 0<x) (hx1 : x≤1) : absorptive (fourier α) x=1 := by
  have C := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=x) (b:=1)
    (f:=absorptive (fourier α)) (f':=fun _ => (0:ℝ))
    (fun t ht => abs_deriv hα small (hx.trans_le (uIcc_of_le hx1 ▸ ht).1)
      (uIcc_of_le hx1 ▸ ht).2) intervalIntegrable_const
  have one : absorptive (fourier α) 1=1 := by
    simp [absorptive,profile_horizon,momentum_horizon]
  rw [one] at C
  simp only [intervalIntegral.integral_zero] at C; linarith

#print axioms exact_absorption
end AdS5CFT4.Gauge.ShearVolterra
