import AdS5CFT4.SUSY.ColorPowerSpan
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
/-! The span of literal site permutations is a unital
adjoint-stable matrix subalgebra, at every color rank. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open Matrix Finset
open scoped Classical BigOperators Matrix

def permSpan (N m:ℕ) : Submodule ℂ (ColorTensor N m) :=
  Submodule.span ℂ (Set.range (permMatrix (N:=N) (m:=m)))

lemma permutation_mem {N m:ℕ} (π:Equiv.Perm (Fin m)) : permMatrix (N:=N) π∈permSpan N m :=
  Submodule.subset_span ⟨π,rfl⟩

lemma perm_identity {N m:ℕ} : permMatrix (N:=N) (Equiv.refl (Fin m))=1 := by
  ext x y
  simp [permMatrix,Matrix.one_apply,Function.comp_def]

lemma perm_mult {N m:ℕ} (π σ:Equiv.Perm (Fin m)) :
    (permMatrix (N:=N) π)*(permMatrix σ)=permMatrix (π.trans σ) := by
  ext x y
  rw [perm_left_general]
  simp only [permMatrix,Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · intro E
    funext i
    have H:=congrFun E (π i)
    simpa [Function.comp_def] using H
  · intro E
    funext i
    have H:=congrFun E (π.symm i)
    simpa [Function.comp_def] using H

lemma perm_adjoint {N m:ℕ} (π:Equiv.Perm (Fin m)) :
    (permMatrix (N:=N) π)ᴴ=permMatrix π.symm := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  simp only [permMatrix,Matrix.of_apply]
  have E:y=x∘π↔x=y∘π.symm := by
    constructor
    · intro H;rw [H];funext i;simp [Function.comp_def]
    · intro H;rw [H];funext i;simp [Function.comp_def]
  by_cases H:y=x∘π
  · have J:=E.mp H;simp only [if_pos H,if_pos J,star_one]
  · have J:¬x=y∘π.symm:=fun C=>H (E.mpr C);simp only [if_neg H,if_neg J,star_zero]

theorem permSpan_one (N m:ℕ) : (1:ColorTensor N m)∈permSpan N m := by
  rw [←perm_identity]
  exact permutation_mem _

theorem permSpan_mul {N m:ℕ} (A:ColorTensor N m) (hA:A∈permSpan N m)
    (B:ColorTensor N m) (hB:B∈permSpan N m) : A*B∈permSpan N m := by
  induction hA using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨π,rfl⟩:=hx
    induction hB using Submodule.span_induction with
    | mem y hy=>obtain ⟨σ,rfl⟩:=hy;rw [perm_mult];exact permutation_mem _
    | zero=>rw [mul_zero];exact (permSpan _ _).zero_mem
    | add y z _ _ hy hz=>rw [Matrix.mul_add];exact (permSpan _ _).add_mem hy hz
    | smul z y _ hy=>rw [Matrix.mul_smul];exact (permSpan _ _).smul_mem _ hy
  | zero=>rw [zero_mul];exact (permSpan _ _).zero_mem
  | add x y _ _ hx hy=>rw [Matrix.add_mul];exact (permSpan _ _).add_mem hx hy
  | smul z x _ hx=>rw [Matrix.smul_mul];exact (permSpan _ _).smul_mem _ hx

theorem permSpan_adjoint {N m:ℕ} (A:ColorTensor N m) (hA:A∈permSpan N m) :
    Aᴴ∈permSpan N m := by
  induction hA using Submodule.span_induction with
  | mem x hx=>obtain ⟨π,rfl⟩:=hx;rw [perm_adjoint];exact permutation_mem _
  | zero=>simp
  | add x y _ _ hx hy=>rw [Matrix.conjTranspose_add];exact (permSpan _ _).add_mem hx hy
  | smul z x _ hx=>rw [Matrix.conjTranspose_smul];exact (permSpan _ _).smul_mem _ hx

#print axioms permSpan_mul
#print axioms permSpan_adjoint
end AdS5CFT4.SUSY.StableColor
