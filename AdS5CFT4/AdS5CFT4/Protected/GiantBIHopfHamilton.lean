import AdS5CFT4.Protected.GiantBIHopfField

/-! The actual nonlinear Legendre map in the homogeneous Hopf frame.
Use the already checked arbitrary-direction Born-Infeld variation;
the transverse components of both responses vanish at the chosen
same-axis E and B. The resulting Hamiltonian is the *original*
electric Legendre inversion, with no truncation in field amplitude.
Energy E includes the giant rest energy; its excitation is N(E−1). -/
noncomputable section
namespace AdS5CFT4.Protected.GiantBI
open Real
open AdS5CFT4.Moduli.D3BornInfeld

def energy(a p:ℝ):ℝ:=sqrt (1+4*a^2+p^2)
def velocity(a p:ℝ):ℝ:=p/energy a p
def magResponse(a p:ℝ):ℝ:=(-2*a)/energy a p
def force(a p:ℝ):ℝ:=2*magResponse a p

lemma energy_pos(a p:ℝ):0<energy a p:=by unfold energy;positivity
lemma energy_sq(a p:ℝ):energy a p^2=1+4*a^2+p^2:=by unfold energy;rw [sq_sqrt (by positivity)]
lemma rad_axis(a e:ℝ):radicand (axis e) (axis (-2*a))=(1-e^2)*(1+4*a^2):=by
 unfold radicand D AdS5CFT4.Moduli.D3BornInfeld.sq dot;simp [axis];ring

lemma actual_K(a p:ℝ):K (axis p) (axis (-2*a))=1+4*a^2+p^2:=by
 unfold K D AdS5CFT4.Moduli.D3BornInfeld.sq dot;simp [axis];ring

lemma actual_electric(a p:ℝ):
 electricFrom (axis p) (axis (-2*a))=axis (velocity a p):=by
 funext i
 unfold electricFrom velocity energy
 rw [actual_K]
 fin_cases i <;>simp [axis,D,AdS5CFT4.Moduli.D3BornInfeld.sq,dot] <;>ring

lemma actual_magnetic(a p:ℝ):
 Hmag (axis p) (axis (-2*a))=axis (magResponse a p):=by
 unfold Hmag electricFrom magResponse energy
 rw [K_symm,actual_K]
 funext i
 fin_cases i <;>simp [axis,D,AdS5CFT4.Moduli.D3BornInfeld.sq,dot] <;>ring

theorem actual_electric_branch(a p:ℝ):0<radicand (axis (velocity a p)) (axis (-2*a)):=by
 rw [←actual_electric]
 exact electricFrom_real _ _

theorem actual_all_components(a p:ℝ):
 displacement (axis (velocity a p)) (axis (-2*a))=axis p ∧
 magneticForce (axis (velocity a p)) (axis (-2*a))=axis (magResponse a p):=by
 have D:displacement (axis (velocity a p)) (axis (-2*a))=axis p:=by rw [←actual_electric,right_inverse]
 refine ⟨D,?_⟩
 rw [←true_magnetic_readback (actual_electric_branch a p),D,actual_magnetic]

/-- All original electric/magnetic directions, not merely the
variation of the reduced scalar oscillator. -/
theorem full_directional_variation(a p:ℝ)(u v:Vec):
 HasDerivAt (fun t=>lagrangian (path (axis (velocity a p)) u t) (path (axis (-2*a)) v t))
  (p*u 0-magResponse a p*v 0) 0:=by
 have H:=normalized_L_joint_jet (actual_electric_branch a p) u v
 rw [(actual_all_components a p).1,(actual_all_components a p).2] at H
 simpa [dot,axis] using H

theorem physical_legendre(a p:ℝ):
 dot (axis p) (axis (velocity a p))-lagrangian (axis (velocity a p)) (axis (-2*a))=energy a p-1:=by
 have H:=actual_legendre_energy (actual_electric_branch a p)
 rw [(actual_all_components a p).1] at H
 rw [ham,actual_K] at H
 exact H

theorem actual_Hp(a p:ℝ):HasDerivAt (energy a) (velocity a p) p:=by
 have H:=((hasDerivAt_pow 2 p).const_add (1+4*a^2)).sqrt
  (show 1+4*a^2+p^2≠0 by positivity)
 convert H using 1
 · rfl
 · unfold velocity energy
   simp
   field_simp [(energy_pos a p).ne'] <;>ring

theorem actual_Ha(a p:ℝ):HasDerivAt (fun x=>energy x p) (-force a p) a:=by
 have H:=((((hasDerivAt_pow 2 a).const_mul 4).const_add 1).add_const (p^2)).sqrt
  (show 1+4*a^2+p^2≠0 by positivity)
 convert H using 1
 · rfl
 · unfold force magResponse energy
   simp
   field_simp [(energy_pos a p).ne'] <;>ring

#print axioms actual_all_components
#print axioms full_directional_variation
#print axioms physical_legendre
#print axioms actual_Hp
#print axioms actual_Ha
end AdS5CFT4.Protected.GiantBI
