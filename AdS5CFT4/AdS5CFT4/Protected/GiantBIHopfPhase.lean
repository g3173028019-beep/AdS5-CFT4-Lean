import AdS5CFT4.Protected.GiantBIHopfPDE

/-! The exact nonlinear solution is sinusoidal in physical time:
for parallel D,B the original Born-Infeld Hamiltonian invariant is
1+D²+B² (the mixed D·B term cancels), not (1+D²)(1+B²).
Thus each positive energy surface has a fixed angular rate 2/E.
The resulting energy-dependent period is derived from the actual
Hamilton equations, not a guessed small-oscillation frequency. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantBI
open Real

def radius(E:ℝ):ℝ:=sqrt (E^2-1)
def frequency(E:ℝ):ℝ:=2/E
def phase(E φ t:ℝ):ℝ:=frequency E*t+φ
def orbitA(E φ t:ℝ):ℝ:=radius E*sin (phase E φ t)/2
def orbitP(E φ t:ℝ):ℝ:=radius E*cos (phase E φ t)
def period(E:ℝ):ℝ:=π*E

lemma radius_sq{E:ℝ}(h:1≤E):radius E^2=E^2-1:=by unfold radius;rw [sq_sqrt (by nlinarith)]

theorem actual_orbit_energy{E:ℝ}(h:1≤E)(φ t:ℝ):energy (orbitA E φ t) (orbitP E φ t)=E:=by
 unfold energy orbitA orbitP
 have H:1+4*(radius E*sin (phase E φ t)/2)^2+(radius E*cos (phase E φ t))^2=E^2:=by
  rw [div_pow,mul_pow,mul_pow,radius_sq h]
  linear_combination (E^2-1)*(sin_sq_add_cos_sq (phase E φ t))
 rw [H,sqrt_sq (by linarith)]

lemma phase_jet(E φ t:ℝ):HasDerivAt (phase E φ) (frequency E) t:=by
 unfold phase
 simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (frequency E)).add_const φ

theorem actual_orbitA_jet{E:ℝ}(h:1≤E)(φ t:ℝ):
 HasDerivAt (orbitA E φ) (velocity (orbitA E φ t) (orbitP E φ t)) t:=by
 have D:=(((phase_jet E φ t).sin).const_mul (radius E)).div_const 2
 convert D using 1
 · rfl
 · unfold velocity
   rw [actual_orbit_energy h]
   unfold orbitP frequency
   ring

theorem actual_orbitP_jet{E:ℝ}(h:1≤E)(φ t:ℝ):
 HasDerivAt (orbitP E φ) (force (orbitA E φ t) (orbitP E φ t)) t:=by
 have D:=((phase_jet E φ t).cos).const_mul (radius E)
 convert D using 1
 · rfl
 · unfold force magResponse
   rw [actual_orbit_energy h]
   unfold orbitA frequency
   ring

lemma phase_period{E:ℝ}(h:1≤E)(φ t:ℝ):phase E φ (t+period E)=phase E φ t+2*π:=by
 unfold phase period frequency
 field_simp [show E≠0 by linarith]
 ring

theorem true_period{E:ℝ}(h:1≤E)(φ:ℝ):
 Function.Periodic (orbitA E φ) (period E) ∧ Function.Periodic (orbitP E φ) (period E):=by
 constructor
 · intro t;unfold orbitA;rw [phase_period h,sin_add_two_pi]
 · intro t;unfold orbitP;rw [phase_period h,cos_add_two_pi]

theorem true_frequency_shift:
 HasDerivAt frequency (-2) 1 ∧ frequency 1=2:=by
 constructor
 · have H:HasDerivAt (fun x:ℝ=>2/x) (-2) 1:=by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (1:ℝ)).inv (by norm_num) |>.const_mul 2
   exact H
 · norm_num [frequency]

theorem redshift{E:ℝ}(h:1<E):frequency E<2 ∧ π<period E:=by
 unfold frequency period
 exact ⟨(div_lt_iff₀ (by linarith)).mpr (by linarith),by nlinarith [Real.pi_pos]⟩

#print axioms actual_orbit_energy
#print axioms actual_orbitA_jet
#print axioms actual_orbitP_jet
#print axioms true_period
#print axioms true_frequency_shift
end AdS5CFT4.Protected.GiantBI
