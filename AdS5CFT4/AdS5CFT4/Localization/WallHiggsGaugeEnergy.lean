import AdS5CFT4.Localization.WallHiggsGaugeTransform

/-! The actual Euclidean coordinate norm is the sum of Frobenius traces.
Under a local gauge change, only four arrow energies can change. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix

noncomputable def frob {a b : Type*} [Fintype a] [Fintype b] (A : Matrix a b ℂ) : ℝ :=
  (Matrix.trace (A*Aᴴ)).re

theorem frob_sum {a b : Type*} [Fintype a] [Fintype b] (A : Matrix a b ℂ) :
    frob A = ∑ i, ∑ j, ‖A i j‖^2 := by
  unfold frob
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj', Complex.re_sum, ← Complex.ofReal_pow]

noncomputable def cost (Q : Quiver) (N : ℕ) : ℝ :=
  ∑ k : Fin N, (frob (Q.up k.val)+frob (Q.down k.val))

theorem norm_deflate (Q : Quiver) (N : ℕ) :
    ‖deflate N Q‖^2 = cost Q N := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [deflate,cost,frob_sum,Fintype.sum_sigma,Fintype.sum_sum_type,Fintype.sum_prod_type]

theorem deflate_inflate {N : ℕ} (x : State N) : deflate N (inflate x) = x := by
  ext ⟨k,e⟩
  cases e with
  | inl ij => obtain ⟨i,j⟩:=ij; simp [deflate,inflate,k.isLt]
  | inr ij => obtain ⟨i,j⟩:=ij; simp [deflate,inflate,k.isLt]

theorem norm_inflate {N : ℕ} (x : State N) : ‖x‖^2=cost (inflate x) N := by
  rw [← norm_deflate,deflate_inflate]

theorem gauge_cost (Q : Quiver) {N k : ℕ} (hk : k+1<N)
    (G H : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :
    cost (gaugeNode Q k G H) N - cost Q N =
      (frob (G*Q.up k)+frob (Q.down k*H)-frob (Q.up k)-frob (Q.down k)) +
      (frob (Q.up (k+1)*H)+frob (G*Q.down (k+1))-frob (Q.up (k+1))-frob (Q.down (k+1))) := by
  let low : Fin N := ⟨k,by omega⟩
  let high : Fin N := ⟨k+1,hk⟩
  let d0 := frob (G*Q.up k)+frob (Q.down k*H)-frob (Q.up k)-frob (Q.down k)
  let d1 := frob (Q.up (k+1)*H)+frob (G*Q.down (k+1))-frob (Q.up (k+1))-frob (Q.down (k+1))
  have hd : ∀ i : Fin N,
      frob ((gaugeNode Q k G H).up i.val)+frob ((gaugeNode Q k G H).down i.val) -
        (frob (Q.up i.val)+frob (Q.down i.val)) =
      (if i=low then d0 else 0)+(if i=high then d1 else 0) := by
    intro i
    by_cases h0 : i=low
    · subst i
      have hn : low≠high := by intro he; have := congrArg Fin.val he; dsimp [low,high] at this; omega
      simp only [low,Fin.val_mk,gauge_up_low,gauge_down_low,ite_true,if_neg hn]
      unfold d0
      ring
    by_cases h1 : i=high
    · subst i
      simp only [high,Fin.val_mk,gauge_up_high,gauge_down_high,ite_true,if_neg h0]
      unfold d1
      ring
    have hh0 : i.val≠k := fun he => h0 (Fin.ext he)
    have hh1 : i.val≠k+1 := fun he => h1 (Fin.ext he)
    simp [h0,h1,gauge_up_other Q k G H hh0 hh1,gauge_down_other Q k G H hh0 hh1]
  unfold cost
  rw [← Finset.sum_sub_distrib]
  simp_rw [hd]
  rw [Finset.sum_add_distrib]
  simp [d0,d1]

#print axioms gauge_cost
end AdS5CFT4.Localization.WallHiggs
