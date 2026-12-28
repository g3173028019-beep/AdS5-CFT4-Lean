import AdS5CFT4.Perturbative.NearBMNTreeMixed
import AdS5CFT4.Perturbative.GiantMagnonFluctDensity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # Genuine unit-mass 1+1 kinematics and LSZ flux normalization.
Reuse the proven mathematical unit-mass dispersion √(1+p²).
Positive-energy two-body momentum/energy conservation permits only
the forward/exchanged momenta. Compute the actual energy/momentum
Jacobian and the four external wave normalizations. The standard
tree LSZ/delta normalization is a physical input, not a proof of
existence of a nonperturbative scattering theory. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN
open Real Complex Matrix
open AdS5CFT4.Perturbative.GiantMagnon.Fluct (omega omega_pos omega_sq omega_jet)

def groupVelocity (p : ℝ) := p/omega p

theorem velocity_jet (p : ℝ) : HasDerivAt groupVelocity (1/omega p^3) p := by
  have D:=(hasDerivAt_id p).div (omega_jet p) (omega_pos p).ne'
  apply D.congr_deriv
  have H:=omega_sq p
  field_simp [(omega_pos p).ne']
  simp only [id_eq]
  linear_combination H

theorem velocity_strict : StrictMono groupVelocity :=
  strictMono_of_deriv_pos (fun p=>by rw [(velocity_jet p).deriv];positivity [omega_pos p])

def realFlux (p q : ℝ) := omega q*p-omega p*q
theorem flux_positive {p q : ℝ} (H : q<p) : 0<realFlux p q := by
  have V:=velocity_strict H
  unfold groupVelocity at V
  unfold realFlux
  have E:0<omega p:=omega_pos p
  have F:0<omega q:=omega_pos q
  rw [div_lt_div_iff₀ F E] at V
  linarith

theorem energy_abs (p : ℝ) : |p|<omega p := by
  have E:=omega_sq p
  have Z:=sq_abs p
  have P:=omega_pos p
  by_contra N
  push_neg at N
  have M:=mul_nonneg (sub_nonneg.mpr N) (show 0≤|p|+omega p by positivity)
  nlinarith

theorem total_timelike (p q : ℝ) : 0<(omega p+omega q)^2-(p+q)^2 := by
  have D:|p+q|<omega p+omega q := (abs_add_le p q).trans_lt (add_lt_add (energy_abs p) (energy_abs q))
  have Z:=mul_pos (sub_pos.mpr D) (show 0<omega p+omega q+|p+q| by positivity [omega_pos p,omega_pos q])
  nlinarith [sq_abs (p+q)]

theorem two_body_branch (p q r s : ℝ) (M : r+s=p+q)
    (H : omega r+omega s=omega p+omega q) : r=p ∨ r=q := by
  let E:=omega p+omega q
  let P:=p+q
  let A:=E^2-P^2
  have A0:0<A:=total_timelike p q
  have Mr:s=P-r:=by dsimp [P];linarith
  have Er:omega s=E-omega r:=by dsimp [E];linarith
  have Br:2*E*omega r=A+2*P*r := by
    have S:=omega_sq s
    rw [Er,Mr] at S
    dsimp [A]
    nlinarith [omega_sq r]
  have Bp:2*E*omega p=A+2*P*p := by
    dsimp [E,P,A]
    linear_combination omega_sq p-omega_sq q
  have Q (x : ℝ) (B : 2*E*omega x=A+2*P*x) :
      4*A*x^2-4*A*P*x+4*E^2-A^2=0 := by
    have T:=congrArg (fun z:ℝ=>z^2) B
    dsimp [A] at T ⊢
    linear_combination T-4*E^2*omega_sq x
  have Z:4*A*(r-p)*(r-q)=0 := by
    have T:=Q r Br
    have U:=Q p Bp
    dsimp [P] at T U ⊢
    linear_combination T-U
  rcases mul_eq_zero.mp Z with V|V
  · rcases mul_eq_zero.mp V with V|V
    · exact False.elim ((mul_ne_zero (by norm_num) A0.ne') V)
    · exact Or.inl (sub_eq_zero.mp V)
  · exact Or.inr (sub_eq_zero.mp V)

/-- Actual partial derivative matrix for (ε(p)+ε(q),p+q). -/
def jac (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![deriv (fun x=>omega x+omega q) p,deriv (fun y=>omega p+omega y) q;
     deriv (fun x=>x+q) p,deriv (fun y=>p+y) q]

theorem jacobian_value (p q : ℝ) :
    (jac p q).det=realFlux p q/(omega p*omega q) := by
  unfold jac
  rw [Matrix.det_fin_two]
  change deriv (fun x=>omega x+omega q) p*deriv (fun y:ℝ=>p+y) q-
    deriv (fun y=>omega p+omega y) q*deriv (fun x:ℝ=>x+q) p=_

  have P1:HasDerivAt (fun x:ℝ=>x+q) 1 p := by simpa using (hasDerivAt_id p).add_const q
  have Q1:HasDerivAt (fun y:ℝ=>p+y) 1 q := by simpa using (hasDerivAt_id q).const_add p
  rw [((omega_jet p).add_const (omega q)).deriv,((omega_jet q).const_add (omega p)).deriv,
    P1.deriv,Q1.deriv]
  unfold realFlux
  field_simp [(omega_pos p).ne',(omega_pos q).ne'] <;>ring

def waveNorm (p : ℝ) := 1/Real.sqrt (2*omega p)
def externalNorm (p q : ℝ) := waveNorm p^2*waveNorm q^2

theorem norm_value (p q : ℝ) : externalNorm p q=1/(4*omega p*omega q) := by
  have H:0<2*omega p:=by positivity [omega_pos p]
  have J:0<2*omega q:=by positivity [omega_pos q]
  unfold externalNorm waveNorm
  rw [div_pow,div_pow,Real.sq_sqrt H.le,Real.sq_sqrt J.le]
  field_simp [(omega_pos p).ne',(omega_pos q).ne'] <;>ring

def lszFactor (p q : ℝ) : ℝ := externalNorm p q/|(jac p q).det|

theorem actual_lsz_factor {p q : ℝ} (H : q<p) :
    lszFactor p q=1/(4*realFlux p q) := by
  have Z:=flux_positive H
  have D:0<(jac p q).det:=by rw [jacobian_value];positivity [omega_pos p,omega_pos q]
  unfold lszFactor
  rw [abs_of_pos D,norm_value,jacobian_value]
  field_simp [(omega_pos p).ne',(omega_pos q).ne',Z.ne'] <;>ring

end AdS5CFT4.Perturbative.NearBMN
#print axioms AdS5CFT4.Perturbative.NearBMN.two_body_branch
#print axioms AdS5CFT4.Perturbative.NearBMN.actual_lsz_factor
