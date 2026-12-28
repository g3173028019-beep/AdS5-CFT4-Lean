import AdS5CFT4.Perturbative.GiantMagnonFluctTime
import AdS5CFT4.Perturbative.GiantMagnonFluctFermion
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! # Actual stationary giant-magnon transmission amplitudes.
The boson meridian and orthogonal waves have the same k+i tanh u
asymptotic coefficients; the reduced positive-frequency fermion has
(ω+k+i tanh u)/(2ω). Their scattering ratio has the exact square-root
relation, independent of branch conventions for the scattering phase.
-/ 
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Fluct
open Complex Real Filter
open scoped Topology

def omega (k : ℝ) : ℝ := Real.sqrt (1+k^2)
theorem omega_pos (k : ℝ) : 0<omega k := by unfold omega;positivity
theorem omega_sq (k : ℝ) : omega k^2=1+k^2 := Real.sq_sqrt (by positivity)
theorem shell (k : ℝ) : (omega k:ℂ)^2=(k:ℂ)^2+1 := by
  exact_mod_cast (show omega k^2=k^2+1 by rw [omega_sq];ring)

def Bamp (k : ℝ) : ℂ := (k+I)/(k-I)
def Famp (k : ℝ) : ℂ := (omega k+k+I)/(omega k+k-I)

theorem plus_ne (x : ℝ) : (x:ℂ)+I≠0 := by
  intro E
  have C:=congrArg Complex.im E
  simp at C
theorem minus_ne (x : ℝ) : (x:ℂ)-I≠0 := by
  intro E
  have C:=congrArg Complex.im E
  simp at C

theorem Bamp_ne (k : ℝ) : Bamp k≠0 := div_ne_zero (plus_ne k) (minus_ne k)
theorem Famp_ne (k : ℝ) : Famp k≠0 := by
  unfold Famp
  exact div_ne_zero (by exact_mod_cast plus_ne (omega k+k)) (by exact_mod_cast minus_ne (omega k+k))

theorem ortho_plus (k : ℝ) : Tendsto (fun u=>(qJ k u).val) atTop (𝓝 (k+I:ℂ)) := by
  have D:=(far_W.1.const_mul I).const_add (k:ℂ)
  simpa [qJ,K,add,mul,jW,add_comm] using D
theorem ortho_minus (k : ℝ) : Tendsto (fun u=>(qJ k u).val) atBot (𝓝 (k-I:ℂ)) := by
  have D:=(far_W.2.const_mul I).const_add (k:ℂ)
  simpa [qJ,K,add,mul,jW,sub_eq_add_neg,add_comm] using D

theorem meridian_plus (k : ℝ) : Tendsto (fun u=>(N k u).val) atTop (𝓝 (k+I:ℂ)) := by
  have D:=far_W.1.mul ((far_W.1.const_mul (k:ℂ)).const_add I)
  simpa [N,rJ,K,add,mul,jW,add_comm] using D
theorem meridian_minus (k : ℝ) : Tendsto (fun u=>(N k u).val) atBot (𝓝 (k-I:ℂ)) := by
  have D:=far_W.2.mul ((far_W.2.const_mul (k:ℂ)).const_add I)
  simpa [N,rJ,K,add,mul,jW,sub_eq_add_neg,←neg_add,add_comm] using D

theorem meridian_localized (k : ℝ) :
    Tendsto (fun u=>(U (omega k) u).val) atTop (𝓝 0) ∧
    Tendsto (fun u=>(V k u).val) atTop (𝓝 0) ∧
    Tendsto (fun u=>(U (omega k) u).val) atBot (𝓝 0) ∧
    Tendsto (fun u=>(V k u).val) atBot (𝓝 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [U,K,mul,jH] using far_H.1.const_mul (omega k:ℂ)
  · simpa [V,rJ,K,mul,add,jH,jW,add_comm] using
      (far_H.1.mul ((far_W.1.const_mul (k:ℂ)).const_add I)).const_mul (-1:ℂ)
  · simpa [U,K,mul,jH] using far_H.2.const_mul (omega k:ℂ)
  · simpa [V,rJ,K,mul,add,jH,jW,add_comm] using
      (far_H.2.mul ((far_W.2.const_mul (k:ℂ)).const_add I)).const_mul (-1:ℂ)

def fermProfile (k : ℝ) (u : ℝ) : ℂ :=
  ((omega k:ℂ)+k+I*W u)/(2*(omega k:ℂ))
theorem actual_phi_profile (k u : ℝ) :
    phi k (omega k) u=fermProfile k u*plane k u := by
  unfold phi fermH fermG fermProfile
  have O:(omega k:ℂ)≠0 := by exact_mod_cast (omega_pos k).ne'
  field_simp [O];ring
theorem ferm_plus (k : ℝ) : Tendsto (fermProfile k) atTop
    (𝓝 (((omega k:ℂ)+k+I)/(2*(omega k:ℂ)))) := by
  unfold fermProfile
  simpa using ((far_W.1.const_mul I).const_add ((omega k:ℂ)+k)).div_const (2*(omega k:ℂ))
theorem ferm_minus (k : ℝ) : Tendsto (fermProfile k) atBot
    (𝓝 (((omega k:ℂ)+k-I)/(2*(omega k:ℂ)))) := by
  unfold fermProfile
  simpa [sub_eq_add_neg] using ((far_W.2.const_mul I).const_add ((omega k:ℂ)+k)).div_const (2*(omega k:ℂ))

theorem actual_phase_square (k : ℝ) : Famp k^2=Bamp k := by
  unfold Famp Bamp
  have O : (omega k:ℂ)+(k:ℂ)-I≠0 := by exact_mod_cast minus_ne (omega k+k)
  field_simp [O,minus_ne k]
  linear_combination -2*I*shell k-2*I*Complex.I_sq

end AdS5CFT4.Perturbative.GiantMagnon.Fluct
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Fluct.actual_phase_square
