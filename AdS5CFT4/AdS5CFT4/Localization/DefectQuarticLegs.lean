import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
/-! # Actual massless AdS₂ boundary-to-bulk legs and twisted polarizations
Use K=z/(z²+(x−a)²) without the common 1/π normalization. The
fourth boundary point at infinity has K∞=z after the conformal
weight rescaling; it is not coincident with any other point.
Compute genuine x,z derivatives, including the ∞ leg. A
complex-null polarization on the line gives bilinear contraction
−(a−b)²/2 and its weight-rescaled ∞ limit −1/2. No Hermitian
conjugate is used in these holomorphic R-symmetry polarizations.
-/
open Real Complex Finset
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticLegs

def den(a z x:ℝ):ℝ:=z^2+(x-a)^2
def K(a z x:ℝ):ℝ:=z/den a z x
def dx(a z x:ℝ):ℝ:=-2*z*(x-a)/(den a z x)^2
def dz(a z x:ℝ):ℝ:=( (x-a)^2-z^2)/(den a z x)^2
def infLeg(z x:ℝ):ℝ:=z
def grad(a b z x:ℝ):ℝ:=z^2*(deriv (K a z) x*deriv (K b z) x+
  deriv (fun w ↦K a w x) z*deriv (fun w ↦K b w x) z)
def gradInf(a z x:ℝ):ℝ:=z^2*(deriv (K a z) x*deriv (infLeg z) x+
  deriv (fun w ↦K a w x) z*deriv (fun w ↦infLeg w x) z)

theorem den_pos {z:ℝ}(Z:0<z)(a x:ℝ):0<den a z x:=by unfold den;positivity
theorem K_pos {z:ℝ}(Z:0<z)(a x:ℝ):0<K a z x:=div_pos Z (den_pos Z a x)
theorem actual_dx {z:ℝ}(Z:0<z)(a x:ℝ):HasDerivAt (K a z) (dx a z x) x:=by
  have D:=(((hasDerivAt_id x).sub_const a).pow 2).const_add (z^2)
  have E:HasDerivAt (den a z) (2*(x-a)) x:=by
    convert D using 1
    · funext t;simp [den,add_comm]
    · simp
  unfold K dx
  apply ((hasDerivAt_const x z).fun_div E (den_pos Z a x).ne').congr_deriv
  ring

theorem actual_dz {z:ℝ}(Z:0<z)(a x:ℝ):HasDerivAt (fun w ↦K a w x) (dz a z x) z:=by
  have E:HasDerivAt (fun w ↦den a w x) (2*z) z:=by
    simpa [den] using ((hasDerivAt_id z).pow 2).add_const ((x-a)^2)
  unfold K dz
  apply ((hasDerivAt_id z).fun_div E (den_pos Z a x).ne').congr_deriv
  try simp only [id_eq]
  unfold den;ring

theorem grad_pair {z:ℝ}(Z:0<z)(a b x:ℝ):
    grad a b z x=K a z x*K b z x-2*(a-b)^2*(K a z x)^2*(K b z x)^2:=by
  unfold grad
  rw [(actual_dx Z a x).deriv,(actual_dx Z b x).deriv,(actual_dz Z a x).deriv,(actual_dz Z b x).deriv]
  unfold dx dz K
  field_simp [(den_pos Z a x).ne',(den_pos Z b x).ne']
  try simp only [id_eq]
  unfold den;ring

theorem grad_infinity {z:ℝ}(Z:0<z)(a x:ℝ):
    gradInf a z x=K a z x*z-2*(K a z x)^2*z^2:=by
  unfold gradInf infLeg
  rw [(actual_dx Z a x).deriv,(actual_dz Z a x).deriv,deriv_const,deriv_id'']
  unfold dz K
  field_simp [(den_pos Z a x).ne']
  try simp only [id_eq]
  unfold den;ring

theorem pair_bound {z:ℝ}(Z:0<z)(a b x:ℝ):
    0≤2*(a-b)^2*K a z x*K b z x ∧2*(a-b)^2*K a z x*K b z x≤2:=by
  constructor
  · positivity [K_pos Z a x,K_pos Z b x]
  · unfold K
    have E:den a z x*den b z x-(a-b)^2*z^2=(z^2+(x-a)*(x-b))^2:=by unfold den;ring
    have P:=den_pos Z a x
    have Q:=den_pos Z b x
    calc 2*(a-b)^2*(z/den a z x)*(z/den b z x)
        =2*((a-b)^2*z^2)/(den a z x*den b z x):=by ring
      _≤2:=by apply (div_le_iff₀ (mul_pos P Q)).2;linarith [sq_nonneg (z^2+(x-a)*(x-b))]
theorem inf_bound {z:ℝ}(Z:0<z)(a x:ℝ):
    0≤2*K a z x*z ∧2*K a z x*z≤2:=by
  constructor
  · positivity [K_pos Z a x]
  · unfold K
    have P:=den_pos Z a x
    calc 2*(z/den a z x)*z=2*z^2/den a z x:=by ring
      _≤2:=by apply (div_le_iff₀ P).2;unfold den;nlinarith [sq_nonneg (x-a)]

def eps(a:ℝ):Fin 5→ℂ:=![(1-(a:ℂ)^2)/2,(a:ℂ),Complex.I*(1+(a:ℂ)^2)/2,0,0]
def epsInf:Fin 5→ℂ:=![-1/2,0,Complex.I/2,0,0]
def bil(u v:Fin 5→ℂ):ℂ:=∑i,u i*v i

theorem bil_finite(a b:ℝ):bil (eps a) (eps b)= -((a-b:ℝ):ℂ)^2/2:=by
  simp [bil,eps,Fin.sum_univ_succ]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem bil_infinity(a:ℝ):bil (eps a) epsInf= -1/2:=by
  simp [bil,eps,epsInf,Fin.sum_univ_succ]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem infinity_null:bil epsInf epsInf=0:=by
  simp [bil,epsInf,Fin.sum_univ_succ]
  ring_nf
  rw [Complex.I_sq]
  norm_num

#print axioms actual_dx
#print axioms actual_dz
#print axioms grad_pair
#print axioms grad_infinity
#print axioms bil_finite
end AdS5CFT4.Localization.DefectQuarticLegs
