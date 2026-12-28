import AdS5CFT4.Gauge.ChaosStarMaster
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
/-! # The genuine logarithmic non-normalizable boundary source at the pole
A finite subtraction cancels the repeated-indicial UV resonance. Keeping
the u³log(u) term makes the driven equation *continuous* all the way to
u=0 rather than pretending the d=4 logarithmic anomaly is absent. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Star
open Real Complex Set Filter
open AdS5CFT4.Gauge.BulkSound
open AdS5CFT4.Gauge.ShearVolterra (Seg)
def seed (u:ℝ):ℝ:=1+u/2-u^2*Real.log u/8+u^3*Real.log u/48
def seed' (u:ℝ):ℝ:=u^2*Real.log u/16+u^2/48-u*Real.log u/4-u/8+1/2
def seed'' (u:ℝ):ℝ:=u*Real.log u/8+5*u/48-Real.log u/4-3/8
def forceR (u:ℝ):ℝ:=(-8*u^2+8*u-(8*u+1)*(u*Real.log u)+40)/(96*(1+u)^2)
def force:S:=⟨fun x=>(forceR x:ℂ),by
  have u:Continuous (fun x:Seg=>(x:ℝ)):=continuous_subtypeVal
  have lg:Continuous (fun x:Seg=>(x:ℝ)*Real.log (x:ℝ)):=Real.continuous_mul_log.comp u
  apply Complex.continuous_ofReal.comp
  unfold forceR
  exact (((((continuous_const.mul (u.pow 2)).add (continuous_const.mul u)).sub (((continuous_const.mul u).add continuous_const).mul lg)).add continuous_const).div
    (continuous_const.mul ((continuous_const.add u).pow 2)) (fun x=>by have h:=x.property.1;dsimp;positivity))⟩
theorem seed_d {u:ℝ} (p:0<u):HasDerivAt seed (seed' u) u:=by
  have d:=hasDerivAt_id' u;have l:=Real.hasDerivAt_log p.ne'
  apply (((((d.div_const 2).const_add 1).sub (((d.pow 2).mul l).div_const 8)).add (((d.pow 3).mul l).div_const 48))).congr_deriv
  unfold seed';simp only [Pi.pow_apply];field_simp [p.ne'];ring
theorem seed_dd {u:ℝ} (p:0<u):HasDerivAt seed' (seed'' u) u:=by
  have d:=hasDerivAt_id' u;have l:=Real.hasDerivAt_log p.ne'
  apply ((((((((d.pow 2).mul l).div_const 16).add ((d.pow 2).div_const 48)).sub ((d.mul l).div_const 4)).sub (d.div_const 8)).add_const (1/2))).congr_deriv
  unfold seed'';simp only [Pi.pow_apply];field_simp [p.ne'];ring
theorem seed_law (u:Seg):eqn u (seed u) (seed' u) (seed'' u)=(u:ℂ)^2*force u:=by
  have h:1+((u:ℝ):ℂ)≠0:=by exact_mod_cast (show 1+(u:ℝ)≠0 by linarith [u.property.1])
  change eqn u ↑(seed u) ↑(seed' u) ↑(seed'' u)=((u:ℝ):ℂ)^2*↑(forceR u)
  unfold eqn V seed seed' seed'' forceR;push_cast;field_simp [h];ring
theorem smooth_seed:Continuous seed:=by
  have m:=Real.continuous_mul_log
  have E:seed=fun u=>1+u/2-u*(u*Real.log u)/8+u^2*(u*Real.log u)/48:=by ext u;unfold seed;ring
  rw [E];exact (((continuous_id.div_const 2).const_add 1).sub ((continuous_id.mul m).div_const 8)).add (((continuous_id.pow 2).mul m).div_const 48)
#print axioms seed_law
end AdS5CFT4.Gauge.Chaos.Star
