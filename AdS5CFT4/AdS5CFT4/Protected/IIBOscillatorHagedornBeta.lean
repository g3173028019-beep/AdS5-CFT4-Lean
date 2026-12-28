import AdS5CFT4.Protected.IIBOscillatorHagedornPhysical
noncomputable section
namespace AdS5CFT4.Protected.IIBOscillatorHagedorn
open Real Filter Set
open scoped Topology
def betaBound(ls:ℝ):ℝ:=2*ls*sqrt A
theorem physical_convergence(C:ChiralCount)(ls β:ℝ)(hls:0<ls)(H:betaBound ls<β):
 Summable (closed C (2*β/ls)):=by
 apply closed_converges
 apply (lt_div_iff₀ hls).2
 unfold betaBound at H
 nlinarith
lemma betaBound_physical(ls:ℝ):betaBound ls=2*sqrt 2*π*ls:=by
 unfold betaBound A
 rw [sqrt_mul (by norm_num:0≤(2:ℝ)),sqrt_sq Real.pi_pos.le];ring
#print axioms physical_convergence
#print axioms betaBound_physical
end AdS5CFT4.Protected.IIBOscillatorHagedorn
