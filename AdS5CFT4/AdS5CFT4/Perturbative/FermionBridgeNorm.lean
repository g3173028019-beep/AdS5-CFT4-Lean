import AdS5CFT4.Perturbative.FermionBridgePhysical
import Mathlib.Basic.Complex.BigOperators

/-! Physical free SU(1|1) wave normalization from the actual ordered
fermion configurations. The one-particle roots are unit phases,
distinct, and periodic; no arbitrary normalization of the Bethe
wave is used. The genuine Slater norm is L^n for n particles. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FermionBridge
open Finset Matrix Complex Function

def actualNormSquare{n l:ℕ}(q:Fin n→ℂ):ℂ:=
  ∑ s:SiteSet n l,
    det (readA (wave q) (sorted s))*star (det (readA (wave q) (sorted s)))

theorem read_adjoint{n l:ℕ}(A:Matrix (Fin n) (Fin l) ℂ)(f:Fin n→Fin l):
    readB Aᴴ f=(readA A f)ᴴ:=by
  ext i j
  rfl

theorem wave_norm_det{n l:ℕ}(q:Fin n→ℂ):
    actualNormSquare (l:=l) q=det ((wave (l:=l) q)*(wave (l:=l) q)ᴴ):=by
  rw [←actual_ordered_det]
  unfold actualNormSquare orderedOverlap
  simp_rw [read_adjoint,det_conjTranspose]

theorem wave_gram{n l:ℕ}(q:Fin n→ℂ)
    (U:∀ i,q i*star (q i)=1)(P:∀ i,q i^l=1)(D:Injective q):
    wave (l:=l) q*(wave (l:=l) q)ᴴ=diagonal (fun _=>(l:ℂ)):=by
  ext i j
  rw [Matrix.mul_apply]
  have A(k:Fin l):wave q i k*(wave q)ᴴ k j=(q i*star (q j))^((k:ℕ)+1):=by
    simp [wave,conjTranspose_apply,star_pow,mul_pow]
  simp_rw [A]
  by_cases E:i=j
  · subst j
    simp_rw [U i]
    simp
  · rw [Matrix.diagonal_apply_ne _ E]
    have Q:q i*star (q j)≠1:=by
      intro H
      have Z:star (q j)≠0:=by intro K;have W:=U j;rw [K,mul_zero] at W;norm_num at W
      exact E (D (mul_right_cancel₀ Z (H.trans (U j).symm)))
    have R:(q i*star (q j))^l=1:=by rw [mul_pow,←star_pow,P,P,star_one,mul_one]
    simp_rw [pow_succ']
    rw [←mul_sum,Fin.sum_univ_eq_sum_range,geom_sum_eq Q,R,sub_self,zero_div,mul_zero]

theorem actual_wave_norm{n l:ℕ}(q:Fin n→ℂ)
    (U:∀ i,q i*star (q i)=1)(P:∀ i,q i^l=1)(D:Injective q):
    actualNormSquare (l:=l) q=(l:ℂ)^n:=by
  rw [wave_norm_det,wave_gram q U P D,det_diagonal]
  simp

theorem actual_real_norm{n l:ℕ}(q:Fin n→ℂ)
    (U:∀ i,q i*star (q i)=1)(P:∀ i,q i^l=1)(D:Injective q):
    (∑ s:SiteSet n l,Complex.normSq (det (readA (wave q) (sorted s))))=(l:ℝ)^n:=by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  push_cast
  have E:=actual_wave_norm q U P D
  unfold actualNormSquare at E
  simpa [←Complex.mul_conj,Complex.star_def] using E

#print axioms actual_real_norm
#print axioms actual_wave_norm
end AdS5CFT4.Perturbative.FermionBridge
