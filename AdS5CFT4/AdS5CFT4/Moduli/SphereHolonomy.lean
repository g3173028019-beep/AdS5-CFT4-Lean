import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/-! Finite-rank holonomy kernel, before taking the saddle. Real parts of
convergent Taylor series give the actual bosonic/fermionic oscillator
log determinants and the Abel-regularized eigenvalue-repulsion kernel.
The diagonal self term N is removed before taking the Haar limit. -/
noncomputable section
namespace AdS5CFT4.Moduli.Holonomy
open Finset Filter Complex
open scoped BigOperators Topology ComplexConjugate

variable {N : ℕ}
def tracePow (U : Fin N→ℂ) (n : ℕ) := ∑i,(U i)^n
def phase (U : Fin N→ℂ) (i j : Fin N) := U i*conj (U j)
def pairLog (b : ℝ) (z : ℂ) := -Real.log ‖1-(b:ℂ)*z‖

theorem adjoint_trace (U : Fin N→ℂ) (n : ℕ) :
    (∑i,∑j,(phase U i j)^n)=((‖tracePow U n‖^2:ℝ):ℂ) := by
  rw [Complex.ofReal_pow,←Complex.mul_conj',tracePow,map_sum,Finset.sum_mul]
  simp [phase,mul_pow,Finset.mul_sum]

theorem one_pair {b : ℝ} (hb : |b|<1) {z : ℂ} (hz : ‖z‖=1) :
    HasSum (fun n : ℕ ↦ (b^n/n)*(z^n).re) (pairLog b z) := by
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log
    (show ‖(b:ℂ)*z‖<1 by simpa [norm_mul,hz,Real.norm_eq_abs] using hb))
  have e : (fun n : ℕ ↦ (((b:ℂ)*z)^n/(n:ℂ)).re) = (fun n : ℕ ↦ b^n/n*(z^n).re) := by
    funext n
    rw [mul_pow]
    rw [show (b:ℂ)^n*z^n/(n:ℂ) = ((b^n/(n:ℝ):ℝ):ℂ)*z^n by push_cast; ring]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [←e]
  simpa only [Complex.neg_re,Complex.log_re,pairLog] using h

def oscLog (U : Fin N→ℂ) (b : ℝ) := ∑i,∑j,pairLog b (phase U i j)
def haarAbel (U : Fin N→ℂ) (b : ℝ) := ∑i,∑j ∈ univ.erase i,pairLog b (phase U i j)

private theorem phase_norm (U : Fin N→ℂ) (hU : ∀i,‖U i‖=1) (i j : Fin N) :
    ‖phase U i j‖=1 := by simp [phase,norm_mul,hU]

theorem oscillator_modes (U : Fin N→ℂ) (hU : ∀i,‖U i‖=1) {b : ℝ} (hb : |b|<1) :
    HasSum (fun n : ℕ ↦ b^n/n*‖tracePow U n‖^2) (oscLog U b) := by
  have h := hasSum_sum (s:=univ) (fun i _ ↦ hasSum_sum (s:=univ)
    (fun j _ ↦ one_pair hb (phase_norm U hU i j)))
  have ee (n : ℕ) : ∑i,∑j,b^n/(n:ℝ)*((phase U i j)^n).re=b^n/n*‖tracePow U n‖^2 := by
    simp only [←Finset.mul_sum]
    congr 1
    simpa only [Complex.re_sum,Complex.ofReal_re] using congrArg Complex.re (adjoint_trace U n)
  convert h using 1
  · funext n; simpa [Finset.sum_apply] using (ee n).symm
  · rfl

theorem haar_modes (U : Fin N→ℂ) (hU : ∀i,‖U i‖=1) {b : ℝ} (hb : |b|<1) :
    HasSum (fun n : ℕ ↦ b^n/n*(‖tracePow U n‖^2-N)) (haarAbel U b) := by
  have d (i : Fin N) : phase U i i=1 := by simp [phase,Complex.mul_conj',hU]
  have hd : HasSum (fun n : ℕ ↦ b^n/n) (pairLog b 1) := by
    simpa using one_pair hb (show ‖(1:ℂ)‖=1 by simp)
  have h := (oscillator_modes U hU hb).sub (hd.mul_left (N:ℝ))
  have ex : oscLog U b-N*pairLog b 1=haarAbel U b := by
    unfold oscLog haarAbel
    have e (i : Fin N) := Finset.sum_erase_add (s:=univ)
      (f:=fun j ↦ pairLog b (phase U i j)) (mem_univ i)
    simp_rw [←e,d,Finset.sum_add_distrib]
    simp
  rw [←ex]
  convert h using 1
  funext n; ring

def haarLog (U : Fin N→ℂ) := -∑ i,∑ j ∈ univ.erase i,Real.log ‖U i-U j‖

private theorem contSum {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι→ℝ→ℝ) (t : ℝ)
    (h : ∀j∈S,ContinuousAt (f j) t) : ContinuousAt (fun b ↦ ∑j∈S,f j b) t := by
  induction S using Finset.induction_on with
  | empty => simpa using (continuousAt_const (y:=(0:ℝ)) (x:=t))
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj ↦ h j (mem_insert_of_mem hj)))

/-- Non-colliding eigenvalues: actual Abel limit, not an exchange of the
singular b=1 Fourier series with diagonal self-energies. -/
theorem measured_haar_limit (U : Fin N→ℂ) (hU : ∀i,‖U i‖=1) (distinct : Function.Injective U) :
    Tendsto (haarAbel U) (𝓝[<] 1) (𝓝 (haarLog U)) := by
  have uv (i j : Fin N) : ‖1-phase U i j‖=‖U i-U j‖ := by
    have e : (1-phase U i j)*U j=U j-U i := by
      rw [sub_mul,one_mul,phase,mul_assoc,Complex.conj_mul',hU]; simp
    have h := congrArg norm e
    simpa [norm_mul,hU,norm_sub_rev] using h
  have ep (i j : Fin N) (hij : j≠i) : ContinuousAt (fun b ↦ pairLog b (phase U i j)) 1 := by
    have nz : ‖(1:ℂ)-(1:ℝ)*phase U i j‖≠0 := by
      simp only [Complex.ofReal_one,one_mul,uv]
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h ↦ hij (distinct h).symm))
    unfold pairLog
    fun_prop (disch := exact nz)
  have h : ContinuousAt (haarAbel U) 1 := by
    unfold haarAbel
    apply contSum; intro i _
    apply contSum; intro j hj
    exact ep i j (mem_erase.mp hj).1
  have v : haarAbel U 1=haarLog U := by
    simp [haarAbel,haarLog,pairLog,uv]
  rw [←v]
  exact h.continuousWithinAt.tendsto

#print axioms oscillator_modes
#print axioms haar_modes
#print axioms measured_haar_limit
end AdS5CFT4.Moduli.Holonomy
