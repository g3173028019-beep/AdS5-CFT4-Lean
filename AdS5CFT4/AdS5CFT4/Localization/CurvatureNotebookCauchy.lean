import AdS5CFT4.Localization.CurvatureNotebookScaledFourier
/-! Exact Cauchy projection of the negative Laurent part from
an inner circle of radius 1/2. Its geometric multiplier gives
an absolute L1 majorant at every physical unit-circle point.
This controls the actual coupling/angle derivatives of the
full series, including every Bessel mode. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureContour (z z_ne z_cont circle_int)
open AdS5CFT4.Localization.CuspLaurent (char_norm)
open AdS5CFT4.Localization.SchurGas (circle)

def projectionWeight(t s:ℝ):ℂ:=inner s/(z t-inner s)
def ratioInner(t s:ℝ):ℂ:=inner s/z t
lemma z_norm(t:ℝ):‖z t‖=1:=char_norm 1 t
lemma ratioInner_norm(t s:ℝ):‖ratioInner t s‖=1/2:=by
  unfold ratioInner
  rw [norm_div,inner_norm,z_norm,div_one]
lemma denominator_ne(t s:ℝ):z t-inner s≠0:=by
  intro H
  have E:=congrArg norm (sub_eq_zero.mp H)
  rw [z_norm,inner_norm] at E
  norm_num at E

lemma projection_cont:Continuous (fun p:ℝ×ℝ=>projectionWeight p.1 p.2):=by
  unfold projectionWeight
  have A:=inner_cont.comp (continuous_snd:Continuous (Prod.snd:ℝ×ℝ→ℝ))
  have B:=z_cont.comp (continuous_fst:Continuous (Prod.fst:ℝ×ℝ→ℝ))
  exact A.div₀ (B.sub A) (fun p=>denominator_ne p.1 p.2)

lemma ratioInner_cont(t:ℝ):Continuous (ratioInner t):=inner_cont.div_const _

theorem actual_weight_series(t s:ℝ):projectionWeight t s=∑'n:ℕ,(ratioInner t s)^(n+1):=by
  have H:‖ratioInner t s‖<1:=by rw [ratioInner_norm];norm_num
  simp_rw [pow_succ]
  rw [tsum_mul_right,tsum_geometric_of_norm_lt_one H]
  have R:1-ratioInner t s≠0:=by
    intro E
    have K:=congrArg norm (sub_eq_zero.mp E)
    rw [norm_one,ratioInner_norm] at K
    norm_num at K
  unfold projectionWeight ratioInner at *
  field_simp [z_ne t,denominator_ne t s,R]

def projectionOf(f:ℝ→ℂ)(t:ℝ):ℂ:=∫s,f s*projectionWeight t s ∂circle

theorem actual_projection_series(f:ℝ→ℂ)(F:Continuous f)(t:ℝ):
    projectionOf f t=∑'n:ℕ,∫s,f s*(ratioInner t s)^(n+1) ∂circle:=by
  let A:ℕ→ℝ→ℂ:=fun n s=>f s*(ratioInner t s)^(n+1)
  have B(n:ℕ):Integrable (A n) circle:=circle_int _ (F.mul ((ratioInner_cont t).pow _))
  have M(n:ℕ):(∫s,‖A n s‖ ∂circle)=(∫s,‖f s‖ ∂circle)*(1/2:ℝ)^(n+1):=by
    unfold A
    simp_rw [norm_mul,norm_pow,ratioInner_norm]
    rw [integral_mul_const]
  have S:Summable (fun n:ℕ=>∫s,‖A n s‖ ∂circle):=by
    simp_rw [M]
    exact ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ))
      (by norm_num))).mul_left _
  unfold projectionOf
  simp_rw [actual_weight_series,←tsum_mul_left]
  exact (integral_tsum_of_summable_integral_norm B S).symm

def genInner(g φ s:ℝ):ℂ:=sinhGenerator g φ (inner s)
lemma genInner_cont(g φ:ℝ):Continuous (genInner g φ):=by
  have A:Continuous (fun s:ℝ=>(inner s)⁻¹):=inner_cont.inv₀ inner_ne
  unfold genInner sinhGenerator
  exact (Complex.continuous_sinh.comp ((inner_cont.add A).const_mul (2*π*(g:ℂ)))).mul
    (((inner_cont.sub A).const_mul (-2*(g:ℂ)*(φ:ℂ))).cexp)

theorem actual_cauchy_projection(g φ:ℝ)(G:0<g)(H:|φ|<π)(t:ℝ):
    projectionOf (genInner g φ) t=Splus g φ (z t):=by
  rw [actual_projection_series _ (genInner_cont g φ)]
  unfold Splus
  apply tsum_congr
  intro n
  have E(s:ℝ):genInner g φ s*(ratioInner t s)^(n+1)=
      (z t)⁻¹^(n+1)*((inner s)^(n+1)*sinhGenerator g φ (inner s)):=by
    unfold ratioInner genInner
    rw [div_pow,div_eq_mul_inv,inv_pow]
    ring
  simp_rw [E]
  rw [integral_const_mul,actual_generator_moment g φ G H]
  ring

#print axioms actual_projection_series
#print axioms actual_cauchy_projection
end AdS5CFT4.Localization.CurvatureNotebookBessel
