import AdS5CFT4.Perturbative.MirrorKinematics
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Exact fixed finite-g physical mirror saddle near zero momentum,
distinct from strong-coupling fixed-length expansion. The positive
curvature is differentiated directly from the continued short shell. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Mirror
open Real Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency true

def mirrorGap(g:ℝ)(Q:ℕ)(v:ℝ):ℝ:=mirrorEnergy g Q v-mirrorEnergy g Q 0
def gapCurvature(g:ℝ)(Q:ℕ):ℝ:=1/((Q:ℝ)*sqrt ((Q:ℝ)^2+16*g^2))

theorem mirrorGap_zero(g:ℝ)(Q:ℕ):mirrorGap g Q 0=0:=sub_self _

theorem mirrorGap_cont(g:ℝ)(Q:ℕ):Continuous (mirrorGap g Q):=by
  unfold mirrorGap mirrorEnergy rapidity massRadius
  exact ((continuous_arsinh.comp ((continuous_const.add (continuous_id.pow 2)).sqrt.div_const _)).const_mul 2).sub continuous_const

theorem mirrorEnergy_zero(g:ℝ)(Q:ℕ):mirrorEnergy g Q 0=2*arsinh ((Q:ℝ)/(4*g)):=by
  unfold mirrorEnergy rapidity massRadius
  rw [zero_pow (by decide:2≠(0:ℕ)),add_zero,sqrt_sq_eq_abs,abs_of_nonneg (Nat.cast_nonneg Q)]

theorem mirrorEnergy_mono_radius{g:ℝ}(G:0<g){Q R:ℕ}{v w:ℝ}
    (H:(Q:ℝ)^2+v^2≤(R:ℝ)^2+w^2):mirrorEnergy g Q v≤mirrorEnergy g R w:=by
  unfold mirrorEnergy rapidity massRadius
  exact mul_le_mul_of_nonneg_left
    (arsinh_strictMono.monotone (div_le_div_of_nonneg_right (sqrt_le_sqrt H) (by positivity))) (by norm_num)

theorem mirrorEnergy_strict_radius{g:ℝ}(G:0<g){Q R:ℕ}{v w:ℝ}
    (H:(Q:ℝ)^2+v^2<(R:ℝ)^2+w^2):mirrorEnergy g Q v<mirrorEnergy g R w:=by
  unfold mirrorEnergy rapidity massRadius
  exact mul_lt_mul_of_pos_left (arsinh_strictMono
    (div_lt_div_of_pos_right (sqrt_lt_sqrt (by positivity) H) (by positivity))) (by norm_num)

theorem mirrorGap_nonneg{g:ℝ}(G:0<g)(Q:ℕ)(v:ℝ):0≤mirrorGap g Q v:=by
  exact sub_nonneg.mpr (mirrorEnergy_mono_radius G (by nlinarith [sq_nonneg v]))

theorem mirrorGap_positive{g:ℝ}(G:0<g)(Q:ℕ){v:ℝ}(V:v≠0):0<mirrorGap g Q v:=by
  exact sub_pos.mpr (mirrorEnergy_strict_radius G (by nlinarith [sq_pos_of_ne_zero V]))

theorem gapCurvature_pos{g:ℝ}(G:0<g){Q:ℕ}(N:0<Q):0<gapCurvature g Q:=by
  have Q0:0<(Q:ℝ):=Nat.cast_pos.mpr N
  unfold gapCurvature
  positivity

#print axioms mirrorEnergy_strict_radius
#print axioms gapCurvature_pos
end AdS5CFT4.Perturbative.MagnonRep.Mirror
