import AdS5CFT4.SUSY.PositiveCrossingRadius
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/-! Positive two-lightcone radial spectral measure. Each actual 4d block
Fourier cell will have two nonnegative powers of the literal ρ coordinates.
No uniform convergence at z=1 is assumed. An actual positive crossed
identity limit follows from summability at a fixed interior radius. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing
open scoped Topology Classical

abbrev UnitOpen:=Ioo (0:ℝ) 1

lemma radial_mono {x y:ℝ}(X:x∈UnitOpen)(Y:y∈UnitOpen)(h:x≤y):rho x≤rho y:=by
  unfold rho
  have P:0<1+sqrt (1-x):=by positivity
  have Q:0<1+sqrt (1-y):=by positivity
  have S:sqrt (1-y)≤sqrt (1-x):=sqrt_le_sqrt (by linarith)
  apply (div_le_div_iff₀ P Q).mpr
  nlinarith

lemma radial_le_source {x:ℝ}(X:x∈UnitOpen):rho x≤x:=by
  rw [actual_radial X.2.le]
  apply div_le_self X.1.le
  nlinarith [sqrt_nonneg (1-x),sq_nonneg (sqrt (1-x))]

lemma radial_cont:Continuous rho:=by
  unfold rho
  exact (continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))).div
    (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))) (fun x=>by positivity)

@[simp] lemma radial_at_zero:rho 0=0:=by norm_num [rho]

structure Mode where
  weight:ℝ
  left:ℝ
  right:ℝ

def lcCell{ι:Type*}(d:ι→Mode)(x y:ℝ)(i:ι):ℝ:=(d i).weight*(rho x)^(d i).left*(rho y)^(d i).right

def lcSum{ι:Type*}(d:ι→Mode)(x y:ℝ):ℝ:=∑'i,lcCell d x y i

def lcFour{ι:Type*}(d:ι→Mode)(x y:ℝ):ℝ:=1+lcSum d x y

def Positive{ι:Type*}(d:ι→Mode):Prop:=∀i,0≤(d i).weight

def PositiveTwist{ι:Type*}(d:ι→Mode):Prop:=∀i,(d i).weight≠0→0<(d i).left ∧ 0<(d i).right

def InteriorSummable{ι:Type*}(d:ι→Mode):Prop:=∀x∈UnitOpen,∀y∈UnitOpen,Summable (lcCell d x y)

lemma lcCell_nonneg{ι:Type*}(d:ι→Mode)(P:Positive d)(x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen)(i:ι):
    0≤lcCell d x y i:=mul_nonneg (mul_nonneg (P i) (rpow_nonneg (radial_pos X.1 X.2).le _))
    (rpow_nonneg (radial_pos Y.1 Y.2).le _)

lemma lcCell_right_mono{ι:Type*}(d:ι→Mode)(P:Positive d)(T:PositiveTwist d)
    (x y b:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen)(B:b∈UnitOpen)(H:y≤b)(i:ι):lcCell d x y i≤lcCell d x b i:=by
  by_cases Z:(d i).weight=0
  · simp [lcCell,Z]
  unfold lcCell
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (radial_pos Y.1 Y.2).le (radial_mono Y B H) (T i Z).2.le)
    (mul_nonneg (P i) (rpow_nonneg (radial_pos X.1 X.2).le _))

lemma tendsto_radial_zero:Tendsto rho (𝓝[>] (0:ℝ)) (𝓝 0):=by
  simpa only [radial_at_zero] using radial_cont.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)

lemma lcCell_identity_limit{ι:Type*}(d:ι→Mode)(T:PositiveTwist d)(x:ℝ)(i:ι):
    Tendsto (fun y=>lcCell d x y i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  by_cases Z:(d i).weight=0
  · simp [lcCell,Z]
  have R:0<(d i).right:=(T i Z).2
  have B:Tendsto (fun y=>rho y^(d i).right) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [zero_rpow R.ne',Function.comp_def] using (continuous_rpow_const R.le).continuousAt.tendsto.comp tendsto_radial_zero
  simpa [lcCell] using B.const_mul ((d i).weight*(rho x)^(d i).left)

theorem actual_crossed_identity{ι:Type*}(d:ι→Mode)(P:Positive d)(T:PositiveTwist d)(S:InteriorSummable d)
    (x:ℝ)(X:x∈UnitOpen):Tendsto (lcFour d x) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have B:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
  have F:∀ᶠ y in 𝓝[>] (0:ℝ),y∈Ioo 0 (1/2:ℝ):=Ioo_mem_nhdsGT (by norm_num)
  have W:∀ᶠ y in 𝓝[>] (0:ℝ),∀i,‖lcCell d x y i‖≤lcCell d x (1/2) i:=by
    filter_upwards [F] with y hy i
    have Y:y∈UnitOpen:=⟨hy.1,hy.2.trans (by norm_num)⟩
    rw [Real.norm_of_nonneg (lcCell_nonneg d P x y X Y i)]
    exact lcCell_right_mono d P T x y (1/2) X Y B hy.2.le i
  have L:=tendsto_tsum_of_dominated_convergence (S x X _ B) (lcCell_identity_limit d T x) W
  change Tendsto (fun y=>1+∑'i,lcCell d x y i) (𝓝[>] (0:ℝ)) (𝓝 1)
  simpa [lcFour,lcSum] using L.const_add (1:ℝ)

#print axioms radial_mono
#print axioms actual_crossed_identity
end AdS5CFT4.SUSY.PositiveLightcone
