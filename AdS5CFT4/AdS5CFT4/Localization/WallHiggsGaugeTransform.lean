import AdS5CFT4.Localization.WallHiggsFiberMinimum

/-! Genuine complex gauge change at one interior quiver node. Both
all complex FI equations and the full flavor moment map remain fixed. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix

def gaugeNode (Q : Quiver) (k : ℕ) (G H : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) : Quiver :=
  ⟨Function.update (Function.update Q.up k (G*Q.up k)) (k+1) (Q.up (k+1)*H),
   Function.update (Function.update Q.down k (Q.down k*H)) (k+1) (G*Q.down (k+1))⟩

@[simp] theorem gauge_up_low (Q : Quiver) (k : ℕ) (G H : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :
    (gaugeNode Q k G H).up k=G*Q.up k := by
  simp [gaugeNode,Function.update_of_ne (show k≠k+1 by omega)]

@[simp] theorem gauge_down_low (Q : Quiver) (k : ℕ) (G H : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :
    (gaugeNode Q k G H).down k=Q.down k*H := by
  simp [gaugeNode,Function.update_of_ne (show k≠k+1 by omega)]

@[simp] theorem gauge_up_high (Q : Quiver) (k : ℕ) (G H : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :
    (gaugeNode Q k G H).up (k+1)=Q.up (k+1)*H := by simp [gaugeNode]

@[simp] theorem gauge_down_high (Q : Quiver) (k : ℕ) (G H : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :
    (gaugeNode Q k G H).down (k+1)=G*Q.down (k+1) := by simp [gaugeNode]

theorem gauge_up_other (Q : Quiver) (k : ℕ) (G H : Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
    {j : ℕ} (h1:j≠k) (h2:j≠k+1) :
    (gaugeNode Q k G H).up j=Q.up j := by simp [gaugeNode,Function.update_of_ne h1,Function.update_of_ne h2]

theorem gauge_down_other (Q : Quiver) (k : ℕ) (G H : Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
    {j : ℕ} (h1:j≠k) (h2:j≠k+1) :
    (gaugeNode Q k G H).down j=Q.down j := by simp [gaugeNode,Function.update_of_ne h1,Function.update_of_ne h2]

theorem gauge_moment_active (Q : Quiver) (k : ℕ) (G H : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :
    moment (gaugeNode Q k G H) (k+1)=G*moment Q (k+1)*H := by
  simp [moment,Matrix.mul_assoc]

theorem gauge_moment_other (Q : Quiver) (k : ℕ) (G H : Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
    (hHG : H*G=1) {j : ℕ} (hj : j≠k+1) :
    moment (gaugeNode Q k G H) j=moment Q j := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [moment]
    by_cases he : j=k+1
    · subst j
      rw [gauge_up_high,gauge_down_high,Matrix.mul_assoc,← Matrix.mul_assoc H,
        hHG,Matrix.one_mul]
    · rw [gauge_up_other Q k G H (by omega) he,gauge_down_other Q k G H (by omega) he]

theorem scalar_conjugate (k : ℕ) (G H : Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
    (hGH : G*H=1) (z : ℂ) : G*Matrix.scalar (Fin (k+1)) z*H=Matrix.scalar _ z := by
  have hs : Matrix.scalar (Fin (k+1)) z = z • (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) := by
    ext i j
    by_cases h : i=j
    · subst j; simp
    · simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply,h]
  rw [hs,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hGH]

theorem gauge_fiFlat (Q : Quiver) (ζ : ℕ → ℂ) (N k : ℕ)
    (G H : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (hHG : H*G=1) (hGH : G*H=1)
    (h : fiFlat Q ζ N) : fiFlat (gaugeNode Q k G H) ζ N := by
  intro j hj
  by_cases h1 : j=k
  · subst j
    rw [gauge_down_low,gauge_up_low,Matrix.mul_assoc,← Matrix.mul_assoc H,
      hHG,Matrix.one_mul,gauge_moment_other Q k G H hHG (by omega)]
    exact h k hj
  by_cases h2 : j=k+1
  · subst j
    rw [gauge_down_high,gauge_up_high,← Matrix.mul_assoc,Matrix.mul_assoc G,
      h (k+1) hj,Matrix.mul_add,Matrix.add_mul,gauge_moment_active,
      scalar_conjugate k G H hGH]
  · rw [gauge_down_other Q k G H h1 h2,gauge_up_other Q k G H h1 h2,
      gauge_moment_other Q k G H hHG h2]
    exact h j hj

theorem gauge_fiber {ζ : ℕ → ℂ} {N k : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hk : k+1<N) {x : State N} (hx : x∈fiber ζ N M)
    (G H : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (hHG : H*G=1) (hGH : G*H=1) :
    deflate N (gaugeNode (inflate x) k G H) ∈ fiber ζ N M := by
  refine ⟨deflate_fiFlat (gauge_fiFlat (inflate x) ζ N k G H hHG hGH hx.1),?_⟩
  rw [inflate_moment_deflate _ le_rfl,gauge_moment_other _ k G H hHG (by omega)]
  exact hx.2

#print axioms gauge_fiber
end AdS5CFT4.Localization.WallHiggs
