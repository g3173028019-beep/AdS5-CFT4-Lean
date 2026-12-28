import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! A real logit parametrization of an open velocity interval.
The actual global profile clock is built in the next leaf; this
is not a constant-mobility approximation to a nonlinear shock. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidShock
open Real Filter Set
open scoped Topology
def sig(y:ℝ):ℝ:=1/(1+exp (-y))
theorem sig_pos(y:ℝ):0<sig y:=by unfold sig;positivity [exp_pos (-y)]
theorem sig_lt(y:ℝ):sig y<1:=by
  unfold sig
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith [exp_pos (-y)]
theorem sig_jet(y:ℝ):HasDerivAt sig (sig y*(1-sig y)) y:=by
  have E:=(((hasDerivAt_id' y).neg).exp).const_add 1
  unfold sig
  apply ((hasDerivAt_const y (1:ℝ)).div E (by positivity : 1+exp (-y)≠0)).congr_deriv
  norm_num
  field_simp [show 1+exp (-y)≠0 by positivity] <;>ring
theorem sig_top:Tendsto sig atTop (𝓝 1):=by
  have E:=tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have S: Tendsto (fun y:ℝ=>1/(1+exp (-y))) atTop (𝓝 (1/(1+0))) :=
    tendsto_const_nhds.div (E.const_add 1) (by norm_num)
  unfold sig
  simpa using S
theorem sig_bot:Tendsto sig atBot (𝓝 0):=by
  have E:=tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
  have C:Tendsto (fun _:ℝ=>(1:ℝ)) atBot (𝓝 1):=tendsto_const_nhds
  have S:Tendsto (fun y:ℝ=>1+exp (-y)) atBot atTop:=by
    simpa only [Function.comp_apply,add_comm] using E.atTop_add C
  unfold sig
  rw [show (fun y:ℝ=>1/(1+exp (-y)))=(fun r:ℝ=>r⁻¹) ∘ (fun y:ℝ=>1+exp (-y)) by funext y;simp [one_div]]
  exact (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp S
def vel(a b y:ℝ):ℝ:=a+(b-a)*sig y
theorem vel_mem {a b:ℝ}(hab:a<b)(y:ℝ):vel a b y∈Ioo a b:=by
  unfold vel
  constructor
  · linarith [mul_pos (sub_pos.mpr hab) (sig_pos y)]
  · nlinarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr (sig_lt y))]
theorem vel_jet {a b:ℝ}(hab:a<b)(y:ℝ):
    HasDerivAt (vel a b) ((vel a b y-a)*(b-vel a b y)/(b-a)) y:=by
  unfold vel
  apply (((sig_jet y).const_mul (b-a)).const_add a).congr_deriv
  field_simp [(sub_pos.mpr hab).ne'] <;>ring
theorem vel_cont(a b:ℝ):Continuous (vel a b):=by
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (((sig_jet y).const_mul (b-a)).const_add a).continuousAt
theorem vel_top(a b:ℝ):Tendsto (vel a b) atTop (𝓝 b):=by
  have E: a+(b-a)*1=b:=by ring
  unfold vel
  simpa [E] using ((sig_top.const_mul (b-a)).const_add a)
theorem vel_bot(a b:ℝ):Tendsto (vel a b) atBot (𝓝 a):=by
  unfold vel
  simpa using ((sig_bot.const_mul (b-a)).const_add a)
#print axioms sig_jet
#print axioms vel_jet
#print axioms vel_top
#print axioms vel_bot
end AdS5CFT4.Gauge.FluidShock
