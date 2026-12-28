import AdS5CFT4.Protected.GlobalTwoFormCanonicalForm
import AdS5CFT4.Protected.GlobalTwoFormPhaseConstraint
import AdS5CFT4.Protected.TwoFormActionDiagonal
/-! On the actual selected single global mode, the original first-order
constraint fixes the two-real-dimensional time flow. Its genuine
canonical symplectic form generates the positive harmonic Hamiltonian.
The original measured IIB quadratic branch coefficient fixes the
absolute amplitude scale. No assertion of full quantum mode completeness. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm
open Complex Real
open AdS5CFT4.Protected.KK.ThreeForm (Slot externalKinetic)
open AdS5CFT4.Protected.KK.ThreeForm.Action (plusMass minusMass physical_diagonal_coefficient)

theorem exact_real_phase_flow(m:ℕ)(x y dx dy r:ℝ)(A:0<r)(B:r<Real.pi/2):
 (∀J:Slot,star (aScale r) (bScale r) (ampExterior m ⟨x,y⟩ ⟨dx,dy⟩ r) J=
 I*(m:ℂ)*ampField m ⟨x,y⟩ r J)↔dx= -frequency m*y∧dy=frequency m*x:=by
 rw [exact_amplitude_flow m _ _ r A B]
 constructor
 · intro E
   constructor
   · have H:=congrArg Complex.re E
     simpa [Complex.mul_re,Complex.mul_im] using H
   · have H:=congrArg Complex.im E
     simpa [Complex.mul_re,Complex.mul_im] using H
 · rintro ⟨Hx,Hy⟩
   apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im,Hx,Hy]

def selectedHamiltonian(K:ℝ)(m:ℕ)(x y:ℝ):ℝ:=
 canonicalCoeff K m*frequency m*(x^2+y^2)

lemma ham_deriv_x(K:ℝ)(m:ℕ)(x y:ℝ):
 HasDerivAt (fun x=>selectedHamiltonian K m x y) (2*canonicalCoeff K m*frequency m*x) x:=by
 have H:=(((hasDerivAt_id' x).pow 2).add_const (y^2)).const_mul
   (canonicalCoeff K m*frequency m)
 convert H using 1 <;>simp [selectedHamiltonian] <;>ring
lemma ham_deriv_y(K:ℝ)(m:ℕ)(x y:ℝ):
 HasDerivAt (fun y=>selectedHamiltonian K m x y) (2*canonicalCoeff K m*frequency m*y) y:=by
 have H:=(((hasDerivAt_id' y).pow 2).const_add (x^2)).const_mul
   (canonicalCoeff K m*frequency m)
 convert H using 1 <;>simp [selectedHamiltonian] <;>ring

theorem actual_hamiltonian_flow(K:ℝ)(m:ℕ)(x y dx dy r:ℝ)(A:0<r)(B:r<Real.pi/2)
 (eq:∀J:Slot,star (aScale r) (bScale r) (ampExterior m ⟨x,y⟩ ⟨dx,dy⟩ r) J=
 I*(m:ℂ)*ampField m ⟨x,y⟩ r J):
 let Ω:=deriv (fun x=>thetaY K m x y) x-deriv (fun y=>thetaX K m x y) y
 deriv (fun x=>selectedHamiltonian K m x y) x=Ω*dy ∧
 deriv (fun y=>selectedHamiltonian K m x y) y= -Ω*dx:=by
 obtain ⟨X,Y⟩:=(exact_real_phase_flow m x y dx dy r A B).mp eq
 dsimp
 rw [actual_canonical_curvature,(ham_deriv_x K m x y).deriv,(ham_deriv_y K m x y).deriv,X,Y]
 constructor <;>ring

theorem selected_positive_energy(K:ℝ)(K0:0<K)(m:ℕ)(x y:ℝ)(H:x≠0∨y≠0):
 0<selectedHamiltonian K m x y:=by
 have C:=canonicalCoeff_positive K K0 m
 have F:0<frequency m:=by unfold frequency;positivity
 have D:0<x^2+y^2:=by rcases H with H|H <;>positivity
 exact mul_pos (mul_pos C F) D

def originalBranchCoeff(L G10:ℝ)(m:ℕ):ℝ:=
 externalKinetic L G10 m*(plusMass m L-minusMass m L)

theorem physical_canonical_amplitude{L G10 G5:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5)(m:ℕ):
 canonicalCoeff (originalBranchCoeff L G10 m) m=
 Real.pi*L^3/(4*G5*(4:ℝ)^m*((m:ℝ)+1)^2*((m:ℝ)+2)):=by
 rw [canonicalCoeff_read,originalBranchCoeff,physical_diagonal_coefficient hL h10 h5 eh]
 field_simp [Real.pi_ne_zero,h5.ne',show (4:ℝ)^m≠0 by positivity,
   show (m:ℝ)+1≠0 by positivity,show (m:ℝ)+2≠0 by positivity]
 ring

theorem unit_canonical_action(K:ℝ)(K0:0<K)(m:ℕ):
 selectedHamiltonian K m ((Real.sqrt (canonicalCoeff K m))⁻¹) 0=frequency m:=by
 have C:=canonicalCoeff_positive K K0 m
 have S:Real.sqrt (canonicalCoeff K m)≠0:=(Real.sqrt_pos.2 C).ne'
 unfold selectedHamiltonian
 rw [inv_pow,Real.sq_sqrt C.le,zero_pow (by decide:2≠0),add_zero]
 field_simp [C.ne']

#print axioms exact_real_phase_flow
#print axioms actual_hamiltonian_flow
#print axioms physical_canonical_amplitude
#print axioms unit_canonical_action
end AdS5CFT4.Protected.GlobalTwoForm
