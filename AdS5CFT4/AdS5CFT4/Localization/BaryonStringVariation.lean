import AdS5CFT4.Localization.BaryonStringShape
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! # Independent finite-cutoff variational proof of the baryon string
The Nambu--Goto graph density is convex in its real slope.
The supporting tangent inequality, weighted by 1/u², gives a global
minimality statement among every continuous slope with the same
endpoint displacement on a fixed finite interval. The conserved
momentum is obtained from the true derivative of the original
density; its Legendre complement is the radial endpoint force.
The free-vertex transversality prescription for the whole D5+F1
system is a stated classical input, not an assertion that the
complete localized D5 BIon or arbitrary multi-string topology has
been minimized.
-/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.BaryonStringVariation
open BaryonStringShape
def ngD(u w:ℝ):ℝ:=sqrt (1+w^2)/u^2
theorem slope_D {u:ℝ}(U:u≠0)(w:ℝ):
    HasDerivAt (ngD u) (w/(u^2*sqrt (1+w^2))) w:=by
  have D:=(((hasDerivAt_id' w).pow 2).const_add 1).sqrt (by positivity : 1+w^2≠0)
  unfold ngD
  apply (D.div_const _).congr_deriv
  dsimp;field_simp [U,(sqrt_pos.2 (by positivity : 0<1+w^2)).ne'] <;>ring
theorem endpoint {u:ℝ}(U:u≠0)(w:ℝ):
    ngD u w-w*deriv (ngD u) w=1/(u^2*sqrt (1+w^2)):=by
  rw [(slope_D U w).deriv];unfold ngD
  have P:sqrt (1+w^2)≠0:=by positivity
  field_simp [U,P]
  rw [sq_sqrt (by positivity : 0≤1+w^2)];ring
theorem supporting(s w:ℝ):
    sqrt (1+s^2)+s/sqrt (1+s^2)*(w-s)≤sqrt (1+w^2):=by
  have P:=sqrt_pos.2 (by positivity : 0<1+s^2)
  have A:1+s*w≤sqrt (1+s^2)*sqrt (1+w^2):=by
    rw [←sqrt_mul (by positivity : 0≤1+s^2)]
    by_cases Z:1+s*w≤0
    · exact Z.trans (sqrt_nonneg _)
    · apply (le_sqrt (lt_of_not_ge Z).le (by positivity)).2
      nlinarith only [sq_nonneg (s-w)]
  have E:(sqrt (1+s^2)+s/sqrt (1+s^2)*(w-s))*sqrt (1+s^2)=1+s*w:=by
    calc _=(sqrt (1+s^2))^2+s*(w-s):=by field_simp [P.ne'] <;>ring
         _=_:=by rw [sq_sqrt (by positivity : 0≤1+s^2)];ring
  apply (mul_le_mul_iff_right₀ P).mp
  rw [mul_comm (sqrt (1+s^2)) (sqrt (1+s^2)+s/sqrt (1+s^2)*(w-s)),E]
  exact A
theorem pointwise {γ u:ℝ}(G:γ∈Ico (0:ℝ) 1)(U:u∈Icc (0:ℝ) 1)(P:0 < u)(w:ℝ):
    ngD u (slope γ u)+γ*(w-slope γ u)≤ngD u w:=by
  have A:=supporting (slope γ u) w
  have H:=div_le_div_of_nonneg_right A (sq_nonneg u)
  have C:γ*(w-slope γ u)=(slope γ u/sqrt (1+(slope γ u)^2)*(w-slope γ u))/u^2:=by
    calc _=(slope γ u/(u^2*sqrt (1+(slope γ u)^2)))*(w-slope γ u):=congrArg (fun r:ℝ ↦r*(w-slope γ u)) (conserved G U P).symm
         _=_:=by field_simp [P.ne',(sqrt_pos.2 (by positivity : 0<1+(slope γ u)^2)).ne'] <;>ring
  unfold ngD;rw [C,←add_div];exact H
theorem minimizer {γ e:ℝ}(G:γ∈Ico (0:ℝ) 1)(P:0 < e)(E:e≤1)(w:ℝ→ℝ)
    (W:ContinuousOn w (Icc e 1))(Dis:(∫u in e..1,w u)=∫u in e..1,slope γ u):
    (∫u in e..1,ngD u (slope γ u))≤∫u in e..1,ngD u (w u):=by
  have S:ContinuousOn (slope γ) (Icc e 1):=(slope_on G).mono (Icc_subset_Icc P.le le_rfl)
  have O:ContinuousOn (fun u ↦ngD u (slope γ u)) (Icc e 1):=by
    unfold ngD
    exact ((Real.continuous_sqrt.continuousOn.comp (continuousOn_const.add (S.pow 2)) (mapsTo_univ _ _)).div (continuousOn_id.pow 2) (fun u U ↦pow_ne_zero _ (P.trans_le U.1).ne'))
  have V:ContinuousOn (fun u ↦ngD u (w u)) (Icc e 1):=by
    unfold ngD
    exact ((Real.continuous_sqrt.continuousOn.comp (continuousOn_const.add (W.pow 2)) (mapsTo_univ _ _)).div (continuousOn_id.pow 2) (fun u U ↦pow_ne_zero _ (P.trans_le U.1).ne'))
  have A:IntervalIntegrable (fun u ↦ngD u (slope γ u)) volume e 1:=ContinuousOn.intervalIntegrable_of_Icc E O
  have B:IntervalIntegrable (fun u ↦ngD u (w u)) volume e 1:=ContinuousOn.intervalIntegrable_of_Icc E V
  have I:IntervalIntegrable w volume e 1:=ContinuousOn.intervalIntegrable_of_Icc E W
  have J:IntervalIntegrable (slope γ) volume e 1:=ContinuousOn.intervalIntegrable_of_Icc E S
  have H:=intervalIntegral.integral_mono_on E (A.add ((I.sub J).const_mul γ)) B
    (fun u U ↦pointwise G ⟨(P.trans_le U.1).le,U.2⟩ (P.trans_le U.1) (w u))
  rw [intervalIntegral.integral_add A ((I.sub J).const_mul γ),intervalIntegral.integral_const_mul,intervalIntegral.integral_sub I J,Dis,sub_self,mul_zero,add_zero] at H
  exact H
#print axioms slope_D
#print axioms endpoint
#print axioms minimizer
end AdS5CFT4.Localization.BaryonStringVariation
