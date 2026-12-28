import AdS5CFT4.Protected.BoundaryPhotonReciprocal
import AdS5CFT4.Protected.BoundaryPhotonLimits

/-! Actual regular Euclidean transverse Maxwell mode in
Poincaré AdS₅, momentum q>0. Independent reciprocal Schwinger
identity I₀=a I₂ gives the radial differential equation,
not a fitted Bessel function. Boundary unit value and IR
vanishing from true dominated convergence. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryPhoton
open Real MeasureTheory Set Filter
open scoped Topology

def arg(q z:ℝ):ℝ:=q^2*z^2/4
def profile(q z:ℝ):ℝ:=moment 0 (arg q z)
def slope(q z:ℝ):ℝ:= -(q^2*z/2)*moment 1 (arg q z)
def acceleration(q z:ℝ):ℝ:= -(q^2/2)*moment 1 (arg q z)+(q^2*z/2)^2*moment 2 (arg q z)
lemma arg_pos{q z:ℝ}(hq:0<q)(hz:0<z):0<arg q z:=by unfold arg;positivity
lemma arg_jet(q z:ℝ):HasDerivAt (arg q) (q^2*z/2) z:=by
  unfold arg
  convert (((hasDerivAt_pow 2 z).const_mul (q^2)).div_const 4) using 1
  ring
theorem actual_profile_jet{q z:ℝ}(hq:0<q)(hz:0<z):HasDerivAt (profile q) (slope q z) z:=by
  have H:=(actual_moment_prime 0 (arg_pos hq hz)).comp z (arg_jet q z)
  convert H using 1
  · rfl
  · simp [slope];ring
theorem actual_slope_jet{q z:ℝ}(hq:0<q)(hz:0<z):HasDerivAt (slope q) (acceleration q z) z:=by
  have H:HasDerivAt (fun t:ℝ=> -(q^2*t/2)) (-(q^2/2)) z:=by
    convert (((hasDerivAt_id z).const_mul (q^2)).div_const 2).neg using 1 <;>simp [Pi.neg_apply]
    funext t;rfl
  have M:=(actual_moment_prime 1 (arg_pos hq hz)).comp z (arg_jet q z)
  convert H.mul M using 1
  · funext t;rfl
  · unfold acceleration;dsimp only [Function.comp_apply];ring

theorem actual_Maxwell_radial{q z:ℝ}(hq:0<q)(hz:0<z):
    acceleration q z-slope q z/z-q^2*profile q z=0:=by
  unfold acceleration slope profile
  rw [actual_Bessel_reciprocal _ (arg_pos hq hz)]
  unfold arg;field_simp [hz.ne'];ring
lemma arg_UV{q:ℝ}(hq:0<q):Tendsto (arg q) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
  have C:Continuous (arg q):=by unfold arg;fun_prop
  have U:ContinuousWithinAt (arg q) (Ioi (0:ℝ)) 0:=C.continuousAt.continuousWithinAt
  have J:Tendsto (arg q) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa [arg] using U.tendsto
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨J,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact arg_pos hq hz

theorem actual_unit_boundary{q:ℝ}(hq:0<q):Tendsto (profile q) (𝓝[>] (0:ℝ)) (𝓝 1):=
  actual_moment0_UV.comp (arg_UV hq)
lemma arg_IR{q:ℝ}(hq:0<q):Tendsto (arg q) atTop atTop:=by
  unfold arg
  have H:Tendsto (fun z:ℝ=>z^2) atTop atTop:=tendsto_pow_atTop (by decide:(2:ℕ)≠0)
  exact ((H.const_mul_atTop (sq_pos_of_pos hq)).atTop_div_const (by norm_num))
theorem actual_regular_interior{q:ℝ}(hq:0<q):Tendsto (profile q) atTop (𝓝 0):=(actual_moment_IR 0).comp (arg_IR hq)
#print axioms actual_profile_jet
#print axioms actual_slope_jet
#print axioms actual_Maxwell_radial
#print axioms actual_unit_boundary
#print axioms actual_regular_interior
end AdS5CFT4.Protected.BoundaryPhoton
