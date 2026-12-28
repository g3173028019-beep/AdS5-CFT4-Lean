import AdS5CFT4.Localization.DefectBootstrapKernelOrder
/-! The true integrated long-block ratio, evaluated on the original
half interval, is strictly decreasing with the physical long dimension.
The proof symmetrizes two measured integrations; no derivative in Δ,
spectrum fit, or assumed convergent OPE appears in this analytic lemma. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.DefectBootstrap

def pairD(a b x y:ℝ):ℝ:=
    (-K1 a x)*K2 b y+K2 b x*(-K1 a y)-(-K1 b x)*K2 a y-K2 a x*(-K1 b y)

theorem pair_value{a b x y:ℝ}(X:x∈half)(Y:y∈half):
    pairD a b x y=(weight x-weight y)*(K2 a x*K2 b y-K2 b x*K2 a y):=by
  unfold pairD
  rw [K1_weight X.1 (by linarith [X.2]),K1_weight (Δ:=b) X.1 (by linarith [X.2]),
    K1_weight Y.1 (by linarith [Y.2]),K1_weight (Δ:=b) Y.1 (by linarith [Y.2])]
  ring

lemma pair_sym(a b x y:ℝ):pairD a b x y=pairD a b y x:=by unfold pairD;ring

theorem pair_pos{a b x y:ℝ}(A:1<a)(B:a<b)(X:x∈half)(Y:y∈half)(J:x≠y):
    0<pairD a b x y:=by
  rcases lt_or_gt_of_ne J with XY|YX
  · rw [pair_value X Y]
    exact mul_pos (sub_pos.mpr (weight_antitone X.1 XY Y.2))
      (sub_pos.mpr (by
        have H:=strict_kernel_order A B X.1 XY Y.2
        linarith only [H,mul_comm (K2 b y) (K2 a x)]))
  · rw [pair_sym,pair_value Y X]
    exact mul_pos (sub_pos.mpr (weight_antitone Y.1 YX X.2))
      (sub_pos.mpr (by
        have H:=strict_kernel_order A B Y.1 YX X.2
        linarith only [H,mul_comm (K2 b x) (K2 a y)]))

def innerD(a b y:ℝ):ℝ:=(-I1 a)*K2 b y+I2 b*(-K1 a y)-(-I1 b)*K2 a y-I2 a*(-K1 b y)

theorem pair_integral{a b:ℝ}(A:1<a)(B:1<b)(y:ℝ):
    Integrable (fun x=>pairD a b x y) μ ∧ (∫x,pairD a b x y ∂μ)=innerD a b y:=by
  let F:=((K1_int A).neg.mul_const (K2 b y))
  let G:=((K2_int B).mul_const (-K1 a y))
  let H:=((K1_int B).neg.mul_const (K2 a y))
  let J:=((K2_int A).mul_const (-K1 b y))
  refine ⟨((F.add G).sub H).sub J,?_⟩
  unfold pairD innerD I1 I2
  have E1:=integral_sub ((F.add G).sub H) J
  have E2:=integral_sub (F.add G) H
  have E3:=integral_add F G
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply] at E1 E2 E3
  rw [E1,E2,E3]
  simp only [integral_mul_const,integral_neg]

theorem inner_pos{a b y:ℝ}(A:1<a)(B:a<b)(Y:y∈half):
    0 < innerD a b y:=by
  have BB:=A.trans B
  have E:=pair_integral A BB y
  rw [←E.2]
  have P:∀ᵐx ∂μ,0<pairD a b x y:=by
    filter_upwards [ae_restrict_mem (μ:=volume) half_measurable,Measure.ae_ne μ y] with x X N
    exact pair_pos A B X Y N
  apply (integral_pos_iff_support_of_nonneg_ae (P.mono (fun _ H=>H.le)) E.1).2
  have F:Function.support (fun x=>pairD a b x y)=ᵐ[μ] univ:=by
    filter_upwards [P] with x X
    simp [Function.support,X.ne']
  rw [measure_congr F]
  change 0<(volume.restrict half) univ
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  unfold half
  rw [Real.volume_Ioo]
  norm_num

def blockRatio(Δ:ℝ):ℝ:=(-I1 Δ)/I2 Δ

theorem integrated_pair_strict{a b:ℝ}(A:1<a)(B:a<b):
    (-I1 b)*I2 a<(-I1 a)*I2 b:=by
  have BB:=A.trans B
  let F:=(K2_int BB).const_mul (-I1 a)
  let G:=(K1_int A).neg.const_mul (I2 b)
  let H:=(K2_int A).const_mul (-I1 b)
  let J:=(K1_int BB).neg.const_mul (I2 a)
  have I:Integrable (innerD a b) μ:=((F.add G).sub H).sub J
  have P:=positive_integral_half _ I (fun y Y=>inner_pos A B Y)
  unfold innerD at P
  have E1:=integral_sub ((F.add G).sub H) J
  have E2:=integral_sub (F.add G) H
  have E3:=integral_add F G
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply] at E1 E2 E3
  rw [E1,E2,E3] at P
  simp only [integral_const_mul,integral_neg] at P
  change 0 < -I1 a*I2 b+I2 b*(-I1 a)-(-I1 b)*I2 a-I2 a*(-I1 b) at P
  linarith only [P,mul_comm (I2 a) (-I1 b),mul_comm (I2 b) (-I1 a)]

theorem actual_ratio_strictAnti:StrictAntiOn blockRatio (Ioi 1):=by
  intro a A b B H
  unfold blockRatio
  exact (div_lt_div_iff₀ (I2_positive (A.trans H)) (I2_positive A)).2 (integrated_pair_strict A H)

#print axioms integrated_pair_strict
#print axioms actual_ratio_strictAnti
end AdS5CFT4.Localization.DefectBootstrap
