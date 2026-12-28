import AdS5CFT4.SUSY.RadialMatrixSpectralGram
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Exact finite-dimensional variational spectroscopy in a
possibly infinite positive physical spectral decomposition.
Given k lower states, any (k+1)-dimensional source trial
space contains a nonzero vector orthogonal to all k lower
state overlap rows. Its actual Euclidean evolution Rayleigh
ratio is at most exp(-h E_k). This is the essential
excited-state Ritz upper dimension bound. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialMatrix
open Real Finset Filter Set
open scoped Topology BigOperators

def rayleigh {m:ℕ}(d:Spectrum m)(t h:ℝ)(x:Fin m→ℝ):ℝ:=
  quadraticRead d (t+h) x/quadraticRead d t x

lemma rayleigh_read {m:ℕ}(d:Spectrum m)(x:Fin m→ℝ){t h:ℝ}(T:0≤t)(H:0<h):
    rayleigh d t h x=positiveRead d (t+h) x/positiveRead d t x:=by
  unfold rayleigh
  rw [actual_quadratic_matrix_read d x T,actual_quadratic_matrix_read d x (by linarith)]

lemma rayleigh_pos {m:ℕ}(d:Spectrum m)(S:separates d)(x:Fin m→ℝ)(X:x≠0)
    {t h:ℝ}(T:0≤t)(H:0<h):0<rayleigh d t h x:=
  div_pos (actual_positive_matrix d S x X (by linarith)) (actual_positive_matrix d S x X T)

def overlapLinear {m:ℕ}(d:Spectrum m)(n:ℕ):(Fin m→ℝ)→ₗ[ℝ]ℝ where
  toFun:=overlap d n
  map_add' x y:=by simp [overlap,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x:=by
    simp only [overlap,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply sum_congr rfl
    intro i _
    ring

def lowerMap {m:ℕ}(d:Spectrum m)(k:ℕ)(U:Submodule ℝ (Fin m→ℝ)):
    U→ₗ[ℝ](Fin k→ℝ):=
  LinearMap.pi (fun j=>(overlapLinear d j.val).comp U.subtype)

theorem trial_annihilates_lower {m:ℕ}(d:Spectrum m)(k:ℕ)(U:Submodule ℝ (Fin m→ℝ))
    (D:k<Module.finrank ℝ U):
    ∃x:Fin m→ℝ,x∈U∧x≠0∧∀j<k,overlap d j x=0:=by
  let A:=lowerMap d k U
  have N:¬Function.Injective A:=by
    intro H
    have J:=LinearMap.finrank_le_finrank_of_injective H
    simp at J
    omega
  obtain ⟨x,y,E,NE⟩:=Function.not_injective_iff.mp N
  let u:=x-y
  have V:A u=0:=by simp [u,map_sub,E]
  have Z:u≠0:=sub_ne_zero.mpr NE
  have Q:(u:Fin m→ℝ)≠0:=by
    intro H;apply Z;exact Subtype.ext H
  refine ⟨u,u.property,Q,?_⟩
  intro j hj
  have W:=congrFun V ⟨j,hj⟩
  exact W

theorem actual_rayleigh_upper {m:ℕ}(d:Spectrum m)(S:separates d)(x:Fin m→ℝ)(X:x≠0)
    (k:ℕ)(A:∀j<k,overlap d j x=0){t h:ℝ}(T:0≤t)(H:0<h):
    rayleigh d t h x≤exp (-h*d.energy k):=by
  have D:0<positiveRead d t x:=by
    rw [←actual_quadratic_matrix_read d x T]
    exact actual_positive_matrix d S x X T
  rw [rayleigh_read d x T H,div_le_iff₀ D]
  unfold positiveRead
  rw [←tsum_mul_left]
  have S1:=actual_positive_summable d x (t:=t+h) (by linarith)
  have S0:Summable (positiveCell d t x):=actual_positive_summable d x T
  apply S1.tsum_le_tsum _ (S0.mul_left _)
  intro j
  by_cases J:j<k
  · simp [positiveCell,A j J]
  · have W:d.energy k≤d.energy j:=d.ordered (le_of_not_gt J)
    have E:exp (-h*d.energy j)≤exp (-h*d.energy k):=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left W (by linarith))
    unfold positiveCell
    have Q:exp (-(t+h)*d.energy j)=exp (-t*d.energy j)*exp (-h*d.energy j):=by
      rw [←exp_add];congr 1;ring
    rw [Q]
    have M:=mul_le_mul_of_nonneg_left E (mul_nonneg (sq_nonneg (overlap d j x))
      (exp_pos (-t*d.energy j)).le)
    convert M using 1 <;>ring

/-- Every (k+1)-dimensional trial space has a Rayleigh
ratio at most the true kth energy's exponential. Thus
maximin generalized eigenvalues give dimensions not
below the corresponding true physical energy. -/
theorem actual_excited_Ritz_cap {m:ℕ}(d:Spectrum m)(S:separates d)
    (k:ℕ)(U:Submodule ℝ (Fin m→ℝ))(D:k<Module.finrank ℝ U)
    {t h:ℝ}(T:0≤t)(H:0<h):
    ∃x:Fin m→ℝ,x∈U∧x≠0∧rayleigh d t h x≤exp (-h*d.energy k):=by
  obtain ⟨x,X,N,A⟩:=trial_annihilates_lower d k U D
  exact ⟨x,X,N,actual_rayleigh_upper d S x N k A T H⟩

#print axioms trial_annihilates_lower
#print axioms actual_excited_Ritz_cap
end AdS5CFT4.SUSY.RadialMatrix
