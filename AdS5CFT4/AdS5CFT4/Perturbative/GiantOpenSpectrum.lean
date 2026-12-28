import AdS5CFT4.Perturbative.GiantOpenDirichlet
import Mathlib.LinearAlgebra.Matrix.ToLin
/-! # Complete actual Dirichlet one-particle spectrum at every length

The sine modes are nonzero genuine finite vectors and have strictly
ordered distinct eigenvalues. Dimension, not an assumed Bethe ansatz
completeness, exhausts the projected one-impurity spectrum.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantOpen
open Matrix Module

def angle (n : ℕ) (m : Sites n) : ℝ := Real.pi*(m.val+1)/(n+2)
def sinMode (n : ℕ) (m i : Sites n) : ℝ := Real.sin (angle n m*(i.val+1))
def energy (n : ℕ) (m : Sites n) : ℝ := 2-2*Real.cos (angle n m)

theorem angle_bounds (n : ℕ) (m : Sites n) : 0<angle n m ∧ angle n m<Real.pi := by
  have hJ : (0:ℝ)<n+2 := by positivity
  have hm : (m.val:ℝ)+1<(n:ℝ)+2 := by exact_mod_cast (show m.val+1<n+2 by have:=m.isLt;omega)
  constructor
  · unfold angle
    positivity
  · unfold angle
    rw [div_lt_iff₀ hJ]
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hm)]

theorem extend_mode (n : ℕ) (m : Sites n) (k : ℕ) (hk : k≤n+2) :
    extend n (sinMode n m) k=Real.sin (angle n m*k) := by
  unfold extend
  by_cases h : 0<k ∧ k<n+2
  · rw [dif_pos h]
    unfold sinMode
    simp only
    rw [show ((k-1:ℕ):ℝ)+1=(k:ℝ) by exact_mod_cast (show k-1+1=k by omega)]
  · rw [dif_neg h]
    have hcase : k=0 ∨ k=n+2 := by omega
    rcases hcase with rfl | rfl
    · simp
    · unfold angle
      have hJ : (n:ℝ)+2≠0 := by positivity
      push_cast
      rw [div_mul_cancel₀ _ hJ,mul_comm Real.pi]
      exact (Real.sin_nat_mul_pi (m.val+1)).symm.trans (by push_cast;rfl)

theorem eigen_eq (n : ℕ) (m : Sites n) :
    H n *ᵥ sinMode n m=energy n m • sinMode n m := by
  funext i
  rw [actual_apply,extend_mode n m i.val (by have:=i.isLt;omega),
    extend_mode n m (i.val+2) (by have:=i.isLt;omega)]
  unfold sinMode energy
  simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  let a := angle n m
  change 2*Real.sin (a*(i.val+1))-Real.sin (a*i.val)-Real.sin (a*(i.val+2))=_
  rw [show a*i.val=a*(i.val+1)-a by ring,show a*(i.val+2)=a*(i.val+1)+a by ring,
    Real.sin_sub,Real.sin_add]
  ring

theorem mode_nonzero (n : ℕ) (m : Sites n) : sinMode n m≠0 := by
  intro h
  let i0 : Sites n := ⟨0,by omega⟩
  have H := congrFun h i0
  change Real.sin (angle n m*(0+1))=0 at H
  rw [zero_add,mul_one] at H
  exact (Real.sin_pos_of_pos_of_lt_pi (angle_bounds n m).1 (angle_bounds n m).2).ne' H

theorem energy_injective (n : ℕ) : Function.Injective (energy n) := by
  apply StrictMono.injective
  intro i j hij
  have ha : angle n i<angle n j := by
    unfold angle
    apply div_lt_div_of_pos_right _ (by positivity)
    apply mul_lt_mul_of_pos_left _ Real.pi_pos
    have h : (i.val:ℝ)<(j.val:ℝ) := by exact_mod_cast hij
    linarith
  have e := Real.strictAntiOn_cos
    (show angle n i∈Set.Icc 0 Real.pi from ⟨(angle_bounds n i).1.le,(angle_bounds n i).2.le⟩)
    (show angle n j∈Set.Icc 0 Real.pi from ⟨(angle_bounds n j).1.le,(angle_bounds n j).2.le⟩) ha
  unfold energy
  linarith

theorem actual_eigenvector (n : ℕ) (m : Sites n) :
    Module.End.HasEigenvector (H n).mulVecLin (energy n m) (sinMode n m) := by
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    exact eigen_eq n m
  · exact mode_nonzero n m

theorem mode_independent (n : ℕ) : LinearIndependent ℝ (sinMode n) :=
  Module.End.eigenvectors_linearIndependent' (H n).mulVecLin (energy n) (energy_injective n) _
    (actual_eigenvector n)

def completeBasis (n : ℕ) : Basis (Sites n) ℝ (Sites n→ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' (sinMode n) (mode_independent n)
    (by simp [Module.finrank_fintype_fun_eq_card])

theorem completeBasis_eq (n : ℕ) (m : Sites n) : completeBasis n m=sinMode n m := by
  simp [completeBasis,coe_basisOfLinearIndependentOfCardEqFinrank']

#print axioms eigen_eq
#print axioms actual_eigenvector
#print axioms completeBasis_eq
end AdS5CFT4.Perturbative.GiantOpen
