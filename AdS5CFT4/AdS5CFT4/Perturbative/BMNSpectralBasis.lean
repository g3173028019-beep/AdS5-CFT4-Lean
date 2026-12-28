import AdS5CFT4.Perturbative.BMNTraceSpace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Complete planar spectrum in the physical cyclic two-X, J-Z sector

The trace-space Hamiltonian is constructed from the actual color-derived
action on an independently proved basis of trace polynomials. No assumption
of Bethe completeness. An explicit nonzero eigenvector is furnished for each
strictly ordered spectral value; dimension now proves exhaustion. The full
finite-color nonplanar remainder is a distinct operator. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN
open scoped BigOperators
open Module
set_option linter.unusedSimpArgs false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure ThreeColors (ι : Type*) where
  i : ι
  j : ι
  k : ι
  hij : i≠j
  hik : i≠k
  hjk : j≠k

def wordBasis (c : ThreeColors ι) (J : ℕ) : Basis (Gap J) ℂ (traceSpace (ι:=ι) J) :=
  Basis.span (cyclicFrame_independent c.i c.j c.k c.hij c.hik c.hjk J)

theorem wordBasis_coe (c : ThreeColors ι) (J : ℕ) (i : Gap J) :
    (wordBasis c J i : Pol ι ℂ)=cyclicFrame J i :=
  congrArg ((↑) : traceSpace (ι:=ι) J → Pol ι ℂ)
    (Basis.span_apply (cyclicFrame_independent c.i c.j c.k c.hij c.hik c.hjk J) i)

def traceVector (J r : ℕ) (hr : r≤J) : traceSpace (ι:=ι) J := ⟨two r (J-r),any_two_mem J r hr⟩

theorem planar_reversal (r s : ℕ) :
    (planarH (twoWord r s) : Pol ι ℂ) = planarH (twoWord s r) := by
  cases r with
  | zero =>
    cases s with
    | zero => rfl
    | succ s => rw [collision_recurrence,collision_reverse]
  | succ r =>
    cases s with
    | zero => rw [collision_reverse,collision_recurrence]
    | succ s =>
      rw [bulk_recurrence,bulk_recurrence,two_flip (s+1) (r+1),two_flip s (r+2),two_flip (s+2) r]
      ring

theorem step_mem (J r : ℕ) (hr : r≤J) : (planarH (twoWord r (J-r)) : Pol ι ℂ) ∈ traceSpace J := by
  rw [path_frame J r hr,pathH]
  have H := any_two_mem (ι:=ι) J r hr
  apply Submodule.add_mem
  · split
    · exact Submodule.zero_mem _
    · rw [two_mul]
      exact Submodule.add_mem _ (Submodule.sub_mem _ H (any_two_mem J (r-1) (by omega))) (Submodule.sub_mem _ H (any_two_mem J (r-1) (by omega)))
  · split
    · rw [two_mul]
      exact Submodule.add_mem _ (Submodule.sub_mem _ H (any_two_mem J (r+1) (by omega))) (Submodule.sub_mem _ H (any_two_mem J (r+1) (by omega)))
    · exact Submodule.zero_mem _

def truePlanarH (c : ThreeColors ι) (J : ℕ) : traceSpace (ι:=ι) J →ₗ[ℂ] traceSpace (ι:=ι) J :=
  (wordBasis c J).constr ℂ fun i => ⟨planarH (twoWord i (J-i)),step_mem J i (by have := i.isLt; omega)⟩

theorem truePlanarH_frame (c : ThreeColors ι) (J : ℕ) (i : Gap J) :
    ((truePlanarH c J ((wordBasis c J) i)) : Pol ι ℂ) = planarH (twoWord i (J-i)) := by
  simp [truePlanarH]

theorem truePlanarH_any (c : ThreeColors ι) (J r : ℕ) (hr : r≤J) :
    (truePlanarH c J (traceVector J r hr) : Pol ι ℂ) = planarH (twoWord r (J-r)) := by
  by_cases h : r≤J/2
  · let i : Gap J := ⟨r,by omega⟩
    have H : wordBasis c J i=traceVector J r hr := by
      apply Subtype.ext
      rw [wordBasis_coe]; rfl
    rw [←H,truePlanarH_frame]
  · let i : Gap J := ⟨J-r,by omega⟩
    have H : wordBasis c J i=traceVector J r hr := by
      apply Subtype.ext
      rw [wordBasis_coe]
      simp [i,cyclicFrame,traceVector,show J-(J-r)=r by omega,two_flip (J-r) r]
    rw [←H,truePlanarH_frame]
    change planarH (twoWord (J-r) (J-(J-r))) = _
    rw [show J-(J-r)=r by omega,planar_reversal]

def eigenTrace (J : ℕ) (m : Gap J) : traceSpace (ι:=ι) J :=
  ∑ r : Fin (J+1), phase (momentum J m) r • traceVector J r (by have := r.isLt; omega)

theorem eigenTrace_coe (J : ℕ) (m : Gap J) :
    (eigenTrace (ι:=ι) J m : Pol ι ℂ) = mode J (momentum J m) := by
  simp only [eigenTrace,Submodule.coe_sum,Submodule.coe_smul_of_tower,traceVector,MvPolynomial.smul_eq_C_mul]
  exact Fin.sum_univ_eq_sum_range (fun r : ℕ => (MvPolynomial.C (phase (momentum J m) r)*two r (J-r) : Pol ι ℂ)) (J+1)

def eigenE (J : ℕ) (m : Gap J) : ℂ := ((8*Real.sin (angle J m)^2 : ℝ):ℂ)

theorem eigenTrace_eigen (c : ThreeColors ι) (J : ℕ) (m : Gap J) :
    Module.End.HasEigenvector (truePlanarH c J) (eigenE J m) (eigenTrace J m) := by
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    apply Subtype.ext
    change (truePlanarH c J (∑ r : Fin (J+1), _ • traceVector J r _) : Pol ι ℂ) = _
    simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower,truePlanarH_any,
      MvPolynomial.smul_eq_C_mul,eigenTrace_coe,eigenE]
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => (MvPolynomial.C (phase (momentum J m) r)*planarH (twoWord r (J-r)) : Pol ι ℂ)) (J+1)]
    exact physical_fourier_mode J m
  · intro h
    have H := congrArg ((↑) : traceSpace (ι:=ι) J → Pol ι ℂ) h
    rw [eigenTrace_coe] at H
    exact physical_mode_nonzero J m (by have := m.isLt; omega) c.i c.j c.k c.hij c.hik c.hjk H

theorem strict_two_energy (J : ℕ) : StrictMono (fun m : Gap J => (8*Real.sin (angle J m)^2 : ℝ)) := by
  intro m n hm
  have hJ : (0:ℝ)<J+1 := by positivity
  have bounds (k : Gap J) : 0≤angle J k ∧ angle J k < Real.pi/2 := by
    constructor
    · unfold angle; positivity
    · rw [angle,div_lt_iff₀ hJ]
      have a : (2:ℝ)*k < (J:ℝ)+1 := by exact_mod_cast (show 2*k.val<J+1 by have := k.isLt; omega)
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr a)]
  have hmn : angle J m < angle J n := by
    unfold angle
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hm) Real.pi_pos) hJ
  have hs := Real.strictMonoOn_sin (show angle J m ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [(bounds m).1,Real.pi_pos],(bounds m).2.le⟩)
    (show angle J n ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [(bounds n).1,Real.pi_pos],(bounds n).2.le⟩) hmn
  have hp := Real.sin_nonneg_of_nonneg_of_le_pi (bounds m).1 (by linarith [(bounds m).2,Real.pi_pos])
  nlinarith [sq_nonneg (Real.sin (angle J n)-Real.sin (angle J m))]

theorem distinct_energies (J : ℕ) : Function.Injective (eigenE J) := by
  intro a b h
  exact (strict_two_energy J).injective (Complex.ofReal_injective h)

theorem eigenTrace_independent (c : ThreeColors ι) (J : ℕ) :
    LinearIndependent ℂ (eigenTrace (ι:=ι) J) :=
  Module.End.eigenvectors_linearIndependent' (truePlanarH c J) (eigenE J) (distinct_energies J) _
    (eigenTrace_eigen c J)

theorem traceSpace_dimension (c : ThreeColors ι) (J : ℕ) :
    finrank ℂ (traceSpace (ι:=ι) J)=J/2+1 := by
  simpa [Gap] using finrank_eq_card_basis (wordBasis c J)

def completeEigenbasis (c : ThreeColors ι) (J : ℕ) : Basis (Gap J) ℂ (traceSpace (ι:=ι) J) :=
  basisOfLinearIndependentOfCardEqFinrank (eigenTrace_independent c J)
    (by rw [traceSpace_dimension c J]; simp [Gap])

theorem completeEigenbasis_apply (c : ThreeColors ι) (J : ℕ) (m : Gap J) :
    (completeEigenbasis c J m : Pol ι ℂ) = mode J (momentum J m) := by
  simpa [completeEigenbasis,coe_basisOfLinearIndependentOfCardEqFinrank] using eigenTrace_coe (ι:=ι) J m

end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.eigenTrace_eigen
#print axioms AdS5CFT4.Perturbative.BMN.completeEigenbasis_apply
