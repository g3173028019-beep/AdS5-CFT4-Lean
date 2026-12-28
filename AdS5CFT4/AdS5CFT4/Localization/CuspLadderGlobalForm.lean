import AdS5CFT4.Perturbative.CuspLadderGroundForm
import AdS5CFT4.Perturbative.CuspLadderWeakLower
/-! Actual full-line factorization of the scalar-ladder Schrödinger
quadratic form at zero Euclidean angle, arXiv:1203.1019 Eq.43,47.
Use the already verified differentiable L² Trial class, not only compact
Dirichlet tests. The true boundary derivative integrates to zero at both
infinite endpoints, without assuming the trial has compact support. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderFinite
open AdS5CFT4.Perturbative.CuspLadder

lemma q_abs_bound{v:ℝ}(V:0 ≤ v)(x:ℝ):|q v x| ≤ v/2:=by
  have S:|sinh (x/2)|≤cosh (x/2):=by
    have P:=cosh_pos (x/2)
    have E:=Real.cosh_sq_sub_sinh_sq (x/2)
    nlinarith [sq_abs (sinh (x/2)),abs_nonneg (sinh (x/2))]
  unfold q
  rw [abs_mul,abs_of_nonneg (div_nonneg V (by norm_num)),abs_div,abs_of_pos (cosh_pos _)]
  exact mul_le_of_le_one_right (div_nonneg V (by norm_num)) ((div_le_one (cosh_pos _)).2 S)

lemma q1_abs_bound{v:ℝ}(V:0 ≤ v)(x:ℝ):|q1 v x|≤v/4:=by
  unfold q1
  rw [abs_of_nonneg (by positivity)]
  have P:1≤cosh (x/2)^2:=by nlinarith [one_le_cosh (x/2)]
  apply (div_le_iff₀ (by positivity:0 < 4*cosh (x/2)^2)).2
  nlinarith only [mul_nonneg V (sub_nonneg.mpr P)]

def boundary(F:Trial)(v x:ℝ):ℝ:=q v x*(F.f x)^2
def boundaryD(F:Trial)(v x:ℝ):ℝ:=q1 v x*(F.f x)^2+2*q v x*(F.f x*F.v x)

lemma boundary_jet(F:Trial)(v x:ℝ):HasDerivAt (boundary F v) (boundaryD F v x) x:=by
  unfold boundary boundaryD
  convert (q_deriv v x).mul ((F.jet x).pow 2) using 1
  simp only [Pi.pow_apply]
  ring

lemma q1_trial_int(F:Trial){v:ℝ}(V:0 ≤ v):Integrable (fun x=>q1 v x*(F.f x)^2):=by
  have M:Continuous F.f:=continuous_iff_continuousAt.mpr (fun x=>(F.jet x).continuousAt)
  apply (F.norm_L1.const_mul (v/4)).mono' ((q1_cont v).mul (M.pow 2)).aestronglyMeasurable
  exact ae_of_all _ (fun x=>by
    rw [Real.norm_eq_abs]
    change |q1 v x*(F.f x)^2| ≤ v/4*(F.f x)^2
    rw [abs_mul,abs_of_nonneg (sq_nonneg (F.f x))]
    exact mul_le_mul_of_nonneg_right (q1_abs_bound V x) (sq_nonneg _))

lemma q_cross_int(F:Trial){v:ℝ}(V:0 ≤ v):Integrable (fun x=>2*q v x*(F.f x*F.v x)):=by
  have I:=trial_cross_L1 F
  apply (I.abs.const_mul v).mono' (((q_cont v).const_mul 2).aestronglyMeasurable.mul I.aestronglyMeasurable)
  exact ae_of_all _ (fun x=>by
    rw [Real.norm_eq_abs]
    change |2*q v x*(F.f x*F.v x)| ≤ v * |F.f x*F.v x|
    rw [abs_mul (2*q v x),abs_mul (2:ℝ),abs_of_pos (by norm_num:0 < (2:ℝ))]
    have H:=mul_le_mul_of_nonneg_right (q_abs_bound V x) (abs_nonneg (F.f x*F.v x))
    linarith only [H])

lemma boundary_int(F:Trial){v:ℝ}(V:0 ≤ v):Integrable (boundaryD F v):=
  (q1_trial_int F V).add (q_cross_int F V)

lemma trial_square_zero_bot(F:Trial):Tendsto (fun x=>F.f x^2) atBot (𝓝 0):=by
  have D:∀x,HasDerivAt (fun y=>F.f y^2) (2*(F.f x*F.v x)) x:=by
    intro x;apply ((F.jet x).pow 2).congr_deriv;ring
  exact tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a:=0) (fun x _=>D x)
    ((trial_cross_L1 F).const_mul 2).integrableOn F.norm_L1.integrableOn
lemma trial_square_zero_top(F:Trial):Tendsto (fun x=>F.f x^2) atTop (𝓝 0):=by
  have D:∀x,HasDerivAt (fun y=>F.f y^2) (2*(F.f x*F.v x)) x:=by
    intro x;apply ((F.jet x).pow 2).congr_deriv;ring
  exact tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a:=0) (fun x _=>D x)
    ((trial_cross_L1 F).const_mul 2).integrableOn F.norm_L1.integrableOn

lemma boundary_zero{l:Filter ℝ}(F:Trial){v:ℝ}(V:0 ≤ v)
    (H:Tendsto (fun x=>F.f x^2) l (𝓝 0)):Tendsto (boundary F v) l (𝓝 0):=by
  apply squeeze_zero_norm' _ (by simpa using H.const_mul (v/2))
  exact Eventually.of_forall (fun x=>by
    rw [boundary,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (F.f x))]
    exact mul_le_mul_of_nonneg_right (q_abs_bound V x) (sq_nonneg _))

theorem boundary_mass_zero(F:Trial){v:ℝ}(V:0 ≤ v):(∫x,boundaryD F v x)=0:=by
  have I:=boundary_int F V
  have A:(∫x in Iic 0,boundaryD F v x)=boundary F v 0:=by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _=>boundary_jet F v x)
      I.integrableOn (boundary_zero F V (trial_square_zero_bot F)),sub_zero]
  have B:(∫x in Ioi 0,boundaryD F v x)= -boundary F v 0:=by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>boundary_jet F v x)
      I.integrableOn (boundary_zero F V (trial_square_zero_top F)),zero_sub]
  rw [←setIntegral_univ,←Iic_union_Ioi (a:=(0:ℝ)),setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi I.integrableOn I.integrableOn,A,B,add_neg_cancel]

#print axioms boundary_mass_zero
end AdS5CFT4.Localization.LadderFinite
