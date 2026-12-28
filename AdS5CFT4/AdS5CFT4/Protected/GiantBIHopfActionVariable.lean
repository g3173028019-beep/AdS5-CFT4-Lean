import AdS5CFT4.Protected.GiantBIHopfPhase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact classical action variable of the genuine nonlinear Hopf
oscillator. The physical D3 overall coefficient N is the earlier
quantized 2π² T₃ L⁴. No EBK or quantum normal-ordering claim is made;
this is a classical Hamiltonian frequency/energy relation. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantBI
open Real Quaternion GiantFluct AdS4CFT3.OneLoop.Frame
open scoped Quaternion

def closedA(E q:ℝ):ℝ:=radius E*sin q/2
def closedP(E q:ℝ):ℝ:=radius E*cos q
def actionVar(E:ℝ):ℝ:=(∫q in 0..2*π,closedP E q*deriv (closedA E) q)/(2*π)
def physicalAction(N:ℕ)(E:ℝ):ℝ:=N*actionVar E
def excitation(N:ℕ)(E:ℝ):ℝ:=N*(E-1)

theorem action_exact{E:ℝ}(h:1≤E):actionVar E=(E^2-1)/4:=by
 have D(q:ℝ):HasDerivAt (closedA E) (radius E*cos q/2) q:=
  ((hasDerivAt_sin q).const_mul (radius E)).div_const 2
 have H(q:ℝ):closedP E q*deriv (closedA E) q=(E^2-1)/2*cos q^2:=by
  rw [(D q).deriv]
  unfold closedP
  calc _=radius E^2/2*cos q^2:=by ring
       _=_:=by rw [radius_sq h]
 simp_rw [actionVar,H]
 rw [intervalIntegral.integral_const_mul,integral_cos_sq]
 simp [cos_two_pi,sin_two_pi]
 field_simp [pi_ne_zero]
 ring

theorem true_action_read(N:ℕ){E:ℝ}(h:1≤E):
 physicalAction N E=N*(E^2-1)/4:=by
 rw [physicalAction,action_exact h]
 ring

theorem true_classical_dispersion(N:ℕ)(hN:0<N){E:ℝ}(h:1≤E):
 excitation N E=(N:ℝ)*(sqrt (1+4*physicalAction N E/N)-1):=by
 rw [excitation,true_action_read N h]
 have H:1+4*((N:ℝ)*(E^2-1)/4)/N=E^2:=by
  field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne']
  ring
 rw [H,sqrt_sq (by linarith)]

/-- All original gauge equations on the full fixed sphere probe,
at every amplitude, with the actual periodic orbit and actual
canonical fields. -/
theorem exact_fixed_probe{E:ℝ}(h:1≤E)(φ t:ℝ)(i j:Fin 3)(q:H):
 bodyDiv (actualD (orbitP E φ) t) q=0 ∧
 deriv (fun s=>actualD (orbitP E φ) s i q) t+
 bodyCodiff (actualH (orbitA E φ) (orbitP E φ) t) i q=0 ∧
 HasDerivAt (fun s=>actualB (orbitA E φ) s i j q)
  (bodyExterior (actualE (orbitA E φ) (orbitP E φ) t) i j q) t:=by
 have D:=original_nonlinear_Euler (orbitA E φ) (orbitP E φ) t (actual_orbitP_jet h φ t) q i
 exact ⟨D.1,D.2,physical_Bianchi _ _ _ (actual_orbitA_jet h φ t) i j q⟩

#print axioms action_exact
#print axioms true_classical_dispersion
#print axioms exact_fixed_probe
end AdS5CFT4.Protected.GiantBI
