import AdS5CFT4.Localization.WallHiggsProjectionStationary
import AdS5CFT4.Localization.WallHiggsRegularOrbit
import Mathlib.Analysis.Matrix.Spectrum

/-! Exact existence of real-flat representatives of every nonempty fixed
flavor complex-FI fiber. This is a set-level moment-map theorem; it does
not assert an isomorphism of quotient schemes or the quantum mirror. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix

def coordProj {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun j => if i=j then 1 else 0)

theorem coordProj_sq {n : ℕ} (i : Fin n) : coordProj i * coordProj i = coordProj i := by
  unfold coordProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  split_ifs <;> simp

theorem coordProj_adj {n : ℕ} (i : Fin n) : (coordProj i)ᴴ=coordProj i := by
  ext j k
  by_cases hj:j=k
  · subst k; simp [coordProj]
  · simp [coordProj,Matrix.conjTranspose_apply,Matrix.diagonal_apply,hj,Ne.symm hj]

theorem projection_separates {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (hD : Dᴴ=D)
    (h : ∀ P : Matrix (Fin n) (Fin n) ℂ, P*P=P → Pᴴ=P → projectionRead P D=0) :
    D=0 := by
  let HD : D.IsHermitian := hD
  let U : Matrix (Fin n) (Fin n) ℂ := HD.eigenvectorUnitary
  have hU : Uᴴ*U=1 := Unitary.coe_star_mul_self HD.eigenvectorUnitary
  have hdiag : Uᴴ*D*U=diagonal (fun j => (HD.eigenvalues j:ℂ)) := by
    have H := HD.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at H
    exact H
  apply HD.eigenvalues_eq_zero_iff.mp
  funext i
  let E := coordProj i
  let P := U*E*Uᴴ
  have hP : P*P=P := by
    calc
      P*P = U*(E*((Uᴴ*U)*E))*Uᴴ := by simp only [P,Matrix.mul_assoc]
      _ = P := by rw [hU,Matrix.one_mul,show E*E=E from coordProj_sq i]
  have hp : Pᴴ=P := by
    unfold P
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      coordProj_adj,Matrix.mul_assoc,E]
  have hz := h P hP hp
  unfold projectionRead P at hz
  have H : Matrix.trace ((U*E*Uᴴ)*D) = Matrix.trace (E*(Uᴴ*D*U)) := by
    calc
      _ = Matrix.trace (U*(E*(Uᴴ*D))) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((E*(Uᴴ*D))*U) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [H,hdiag] at hz
  unfold E coordProj at hz
  rw [Matrix.diagonal_mul_diagonal] at hz
  simpa [Matrix.trace] using hz

theorem realMoment_hermitian (Q : Quiver) (k : ℕ) :
    (realMoment Q k)ᴴ=realMoment Q k := by
  simp [realMoment,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul]

theorem every_fiber_dflat {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} {ζ : ℕ → ℂ}
    (hn : (fiber ζ N M).Nonempty) :
    ∃ Q : Quiver, fiFlat Q ζ N ∧ realFlat Q N ∧ moment Q N=M := by
  obtain ⟨x,hx,hmin⟩ := fiber_minimizer hn
  refine ⟨inflate x,hx.1,?_,hx.2⟩
  intro k hk
  change realMoment (inflate x) k=0
  exact projection_separates _ (realMoment_hermitian _ _) (fun P hP hs =>
    projection_stationary hx hmin hk P hP hs)

theorem fi_DF_image_iff (ζ : ℕ → ℂ) (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    M.charpoly=fiPoly ζ N ↔
      ∃ Q : Quiver, fiFlat Q ζ N ∧ realFlat Q N ∧ moment Q N=M := by
  constructor
  · intro h
    exact every_fiber_dflat (fiber_nonempty h)
  · rintro ⟨Q,hQ,_,rfl⟩
    exact characteristic_fi Q ζ N hQ

#print axioms fi_DF_image_iff
end AdS5CFT4.Localization.WallHiggs
