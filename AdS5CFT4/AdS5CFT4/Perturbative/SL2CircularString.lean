import AdS5CFT4.Perturbative.PenroseGlobalFrame
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Actual (S,J) rigid circular string in global AdS₃×S¹

Distinct from the compact two-spin S³ circular string and the folded
AdS GKP branch. On the prior literal global equal-radius target,
t=κτ, ρ=constant, AdS angle φ=ωτ+kσ, sphere angle ψ=wτ+mσ.
Derive both worldsheet constraints and radial stationarity from the
actual pullback. T=√λ is the dimensionless string tension factor.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2Circular
open Real Penrose
open scoped Interval

def circle (φ : ℝ) : Four := ![cos φ,sin φ,0,0]
def cvel (φ v : ℝ) : Four := ![-sin φ*v,cos φ*v,0,0]

theorem circle_unit (φ : ℝ) : d4 (circle φ) (circle φ)=1 := by
  simp [d4,circle,Fin.sum_univ_succ]
  nlinarith [sin_sq_add_cos_sq φ]

theorem cvel_dot (φ v z : ℝ) : d4 (cvel φ v) (cvel φ z)=v*z := by
  simp [d4,cvel,Fin.sum_univ_succ]
  linear_combination (v*z)*(sin_sq_add_cos_sq φ)

theorem cvel_tangent (φ v : ℝ) : d4 (circle φ) (cvel φ v)=0 := by
  simp [d4,circle,cvel,Fin.sum_univ_succ]
  ring

theorem actual_circle_velocity (φ v : ℝ) (i : Fin 4) :
    HasDerivAt (fun t=>circle (φ+v*t) i) (cvel φ v i) 0 := by
  have H := (hasDerivAt_const_mul (x:=(0:ℝ)) v).const_add φ
  fin_cases i
  · simpa [circle,cvel] using H.cos
  · simpa [circle,cvel] using H.sin
  · change HasDerivAt (fun _ : ℝ=>0) 0 0
    exact hasDerivAt_const _ _
  · change HasDerivAt (fun _ : ℝ=>0) 0 0
    exact hasDerivAt_const _ _

def tauVel (φ κ ω w : ℝ) : GlobalVel := ⟨κ,w,0,0,cvel φ ω,0⟩
def sigmaVel (φ k m : ℝ) : GlobalVel := ⟨0,m,0,0,cvel φ k,0⟩

theorem actual_pullback (ρ φ κ ω w k m : ℝ) :
    global 1 ρ 0 (tauVel φ κ ω w) (tauVel φ κ ω w)=
      -cosh ρ^2*κ^2+sinh ρ^2*ω^2+w^2 ∧
    global 1 ρ 0 (sigmaVel φ k m) (sigmaVel φ k m)=sinh ρ^2*k^2+m^2 ∧
    global 1 ρ 0 (tauVel φ κ ω w) (sigmaVel φ k m)=sinh ρ^2*ω*k+w*m := by
  simp [global,tauVel,sigmaVel,cvel_dot]
  constructor
  · ring
  · constructor <;> first | trivial | ring

def lag (ρ κ ω w k m : ℝ) : ℝ :=
  (-cosh ρ^2*κ^2+sinh ρ^2*(ω^2-k^2)+w^2-m^2)/2

theorem actual_L (ρ φ κ ω w k m : ℝ) :
    (global 1 ρ 0 (tauVel φ κ ω w) (tauVel φ κ ω w)-
      global 1 ρ 0 (sigmaVel φ k m) (sigmaVel φ k m))/2=lag ρ κ ω w k m := by
  obtain ⟨A,B,_⟩:=actual_pullback ρ φ κ ω w k m
  rw [A,B,lag]
  ring

theorem radial_variation (ρ κ ω w k m : ℝ) :
    HasDerivAt (fun x=>lag x κ ω w k m)
      (sinh ρ*cosh ρ*(ω^2-k^2-κ^2)) ρ := by
  unfold lag
  convert ((((Real.hasDerivAt_cosh ρ).pow 2).neg.mul_const (κ^2)).add
    (((Real.hasDerivAt_sinh ρ).pow 2).mul_const (ω^2-k^2))).add_const (w^2-m^2) |>.div_const 2 using 1 <;>
    first | (funext x; simp [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.pow_apply];ring) | ring

theorem actual_noether_derivs (ρ κ ω w k m : ℝ) :
    HasDerivAt (fun x=>lag ρ x ω w k m) (-cosh ρ^2*κ) κ ∧
    HasDerivAt (fun x=>lag ρ κ x w k m) (sinh ρ^2*ω) ω ∧
    HasDerivAt (fun x=>lag ρ κ ω x k m) w w := by
  unfold lag
  constructor
  · convert (((hasDerivAt_pow 2 κ).const_mul (-cosh ρ^2)).add_const
      (sinh ρ^2*(ω^2-k^2)+w^2-m^2)).div_const 2 using 1 <;> first | (funext x; simp [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.pow_apply];ring) | ring
  constructor
  · convert ((((hasDerivAt_pow 2 ω).sub_const (k^2)).const_mul (sinh ρ^2)).add_const
      (-cosh ρ^2*κ^2+w^2-m^2)).div_const 2 using 1 <;> first | (funext x; simp [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.pow_apply];ring) | ring
  · convert (((hasDerivAt_pow 2 w).add_const
      (-cosh ρ^2*κ^2+sinh ρ^2*(ω^2-k^2)-m^2)).div_const 2) using 1 <;> first | (funext x; simp [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.pow_apply];ring) | ring

theorem actual_constraints (ρ φ κ ω w k m : ℝ)
    (hω : ω^2=κ^2+k^2) (hκ : κ^2=w^2+m^2+2*k^2*sinh ρ^2)
    (hcross : k*ω*sinh ρ^2+m*w=0) :
    global 1 ρ 0 (tauVel φ κ ω w) (sigmaVel φ k m)=0 ∧
    global 1 ρ 0 (tauVel φ κ ω w) (tauVel φ κ ω w)+
      global 1 ρ 0 (sigmaVel φ k m) (sigmaVel φ k m)=0 ∧
    HasDerivAt (fun x=>lag x κ ω w k m) 0 ρ := by
  obtain ⟨A,B,C⟩:=actual_pullback ρ φ κ ω w k m
  rw [A,B,C,cosh_sq]
  constructor
  · linear_combination hcross
  constructor
  · rw [hω];nlinarith
  · convert radial_variation ρ κ ω w k m using 1
    rw [hω]
    ring

def energy (T ρ κ : ℝ) := T*cosh ρ^2*κ
def spin (T ρ ω : ℝ) := T*sinh ρ^2*ω
def charge (T w : ℝ) := T*w

theorem actual_integrated_charges (T ρ κ ω w k m : ℝ) :
    (∫ σ in 0..2*π,-deriv (fun x=>lag ρ x ω w k m) κ)/(2*π)*T=energy T ρ κ ∧
    (∫ σ in 0..2*π,deriv (fun x=>lag ρ κ x w k m) ω)/(2*π)*T=spin T ρ ω ∧
    (∫ σ in 0..2*π,deriv (fun x=>lag ρ κ ω x k m) w)/(2*π)*T=charge T w := by
  obtain ⟨A,B,C⟩:=actual_noether_derivs ρ κ ω w k m
  rw [A.deriv,B.deriv,C.deriv]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,neg_mul,neg_neg,energy,spin,charge]
  constructor
  · field_simp [Real.pi_ne_zero] <;> ring
  constructor <;> field_simp [Real.pi_ne_zero] <;> ring

#print axioms actual_pullback
#print axioms actual_L
#print axioms actual_constraints
#print axioms actual_integrated_charges
end AdS5CFT4.Perturbative.SL2Circular
