import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! Linear equilibrium jet of the actual flat four-dimensional conformal
Landau stress. The transient BRSSS constitutive equation is a selected
effective model (Baier et al. arXiv:0712.2451), not an exact microscopic
equation or a statement about its large-gradient validity. All velocities
and stress components below are perturbations about the uniform rest state. -/
noncomputable section
namespace AdS5CFT4.Gauge.RelaxedHydro
abbrev Space := Fin 3
abbrev ST := Fin 4
def flat (i j : ST) : ℝ := if i=j then if i=0 then -1 else 1 else 0
def rest (i : ST) : ℝ := if i=0 then 1 else 0
def spatial (u : Space→ℝ) : ST→ℝ := Fin.cases 0 u
def stressLift (P : Space→Space→ℝ) (i j : ST) : ℝ :=
  Fin.cases 0 (fun a=>Fin.cases 0 (P a) j) i
def U (u : Space→ℝ) (s : ℝ) (i:ST):ℝ:=rest i+s*spatial u i
def physicalStress (w e : ℝ) (u:Space→ℝ)(P:Space→Space→ℝ)(s:ℝ)(i j:ST):ℝ:=
  (w+4*s*e/3)*U u s i*U u s j+(w/4+s*e/3)*flat i j+s*stressLift P i j
def stressJet(w e:ℝ)(u:Space→ℝ)(P:Space→Space→ℝ)(i j:ST):ℝ:=
  4*e/3*rest i*rest j+w*(spatial u i*rest j+rest i*spatial u j)+e/3*flat i j+stressLift P i j

theorem actual_stress_derivative (w e:ℝ)(u:Space→ℝ)(P:Space→Space→ℝ)(i j:ST):
    HasDerivAt (fun s=>physicalStress w e u P s i j) (stressJet w e u P i j) 0 := by
  have hu (k:ST) : HasDerivAt (fun s:ℝ=>U u s k) (spatial u k) 0 := by
    have H := (hasDerivAt_const 0 (rest k)).add ((hasDerivAt_id (0:ℝ)).mul_const (spatial u k))
    change HasDerivAt (fun s=>U u s k) _ 0 at H
    convert H using 1 <;> simp
  have h₁: HasDerivAt (fun s:ℝ=>w+4*s*e/3) (4*e/3) 0 := by
    have M := (hasDerivAt_const 0 w).add ((((hasDerivAt_id (0:ℝ)).const_mul 4).mul_const e).div_const 3)
    change HasDerivAt (fun s:ℝ=>w+4*s*e/3) _ 0 at M
    convert M using 1 <;> simp
  have h₂: HasDerivAt (fun s:ℝ=>w/4+s*e/3) (e/3) 0 := by
    have M := (hasDerivAt_const 0 (w/4)).add (((hasDerivAt_id (0:ℝ)).mul_const e).div_const 3)
    change HasDerivAt (fun s:ℝ=>w/4+s*e/3) _ 0 at M
    convert M using 1 <;> simp
  have H := (((h₁.mul (hu i)).mul (hu j)).add (h₂.mul_const (flat i j))).add ((hasDerivAt_id (0:ℝ)).mul_const (stressLift P i j))
  change HasDerivAt (fun s=>physicalStress w e u P s i j) _ 0 at H
  convert H using 1
  simp [stressJet,U,Pi.mul_apply]
  ring

theorem actual_rest_constraints (u:Space→ℝ)(P:Space→Space→ℝ)(h:∑i,P i i=0):
    (∀s, ∑i:ST,flat i i*(U u s i)^2= -1+s^2*∑i:Space,(u i)^2) ∧
    (∀j:ST, stressLift P 0 j=0) ∧ (∑i:ST,flat i i*stressLift P i i=0) := by
  refine ⟨?_,?_,?_⟩
  · intro s
    simp [Fin.sum_univ_succ, flat,U,rest,spatial] <;>ring
  · intro j; rfl
  · simpa [Fin.sum_univ_succ,flat,stressLift] using h

theorem actual_landau_blocks(w e:ℝ)(u:Space→ℝ)(P:Space→Space→ℝ):
    stressJet w e u P 0 0=e ∧
    (∀i:Space,stressJet w e u P 0 i.succ=w*u i) ∧
    (∀i:Space,stressJet w e u P i.succ 0=w*u i) ∧
    (∀i j:Space,stressJet w e u P i.succ j.succ=e/3*(if i=j then 1 else 0)+P i j) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [stressJet,rest,spatial,flat,stressLift] <;>ring
  · intro i; simp [stressJet,rest,spatial,flat,stressLift,Ne.symm (Fin.succ_ne_zero i)]
  · intro i; simp [stressJet,rest,spatial,flat,stressLift]
  · intro i j;simp [stressJet,rest,spatial,flat,stressLift]
#print axioms actual_stress_derivative
#print axioms actual_rest_constraints
#print axioms actual_landau_blocks
end AdS5CFT4.Gauge.RelaxedHydro
