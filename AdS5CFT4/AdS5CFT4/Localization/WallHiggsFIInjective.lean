import AdS5CFT4.Localization.WallHiggsMoment
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A strictly nonzero real FI chamber for the actual T[SU(N)] quiver.
Take the sign chamber in which forward arrows become injections. This
is not the zero-real-FI nilpotent-cone image: complete flags now survive. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix Complex
open scoped ComplexOrder

def chamFlat (Q : Quiver) (ρ : ℕ→ℝ) (N : ℕ) : Prop :=
  ∀k:ℕ,k+1<N →
    Q.up k*(Q.up k)ᴴ-(Q.down k)ᴴ*Q.down k-
      (Q.up (k+1))ᴴ*Q.up (k+1)+Q.down (k+1)*(Q.down (k+1))ᴴ =
      (-(ρ (k+1):ℂ)) • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ)

def quadRe {n:ℕ} (M:Matrix (Fin n) (Fin n) ℂ) (v:Fin n→ℂ) : ℝ :=
  (star v ⬝ᵥ (M *ᵥ v)).re

theorem quad_add {n:ℕ} (M L:Matrix (Fin n) (Fin n) ℂ) (v:Fin n→ℂ) :
    quadRe (M+L) v=quadRe M v+quadRe L v := by
  unfold quadRe; rw [add_mulVec,dotProduct_add,Complex.add_re]

theorem quad_sub {n:ℕ} (M L:Matrix (Fin n) (Fin n) ℂ) (v:Fin n→ℂ) :
    quadRe (M-L) v=quadRe M v-quadRe L v := by
  unfold quadRe; rw [sub_mulVec,dotProduct_sub,Complex.sub_re]

theorem quad_gram {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℂ) (v:Fin n→ℂ) :
    quadRe (Aᴴ*A) v=(star (A*ᵥv) ⬝ᵥ (A*ᵥv)).re := by
  unfold quadRe
  rw [←mulVec_mulVec,dotProduct_mulVec,←star_mulVec]

theorem quad_self_nonneg {n:ℕ} (v:Fin n→ℂ) :
    0≤(star v ⬝ᵥ v).re :=
  (RCLike.nonneg_iff.mp (dotProduct_star_self_nonneg v)).1

theorem quad_self_pos {n:ℕ} {v:Fin n→ℂ} (hv:v≠0) :
    0<(star v ⬝ᵥ v).re :=
  (RCLike.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1

theorem quad_other_gram {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℂ) (v:Fin m→ℂ) :
    quadRe (A*Aᴴ) v=(star (Aᴴ*ᵥv) ⬝ᵥ (Aᴴ*ᵥv)).re := by
  simpa only [conjTranspose_conjTranspose] using quad_gram Aᴴ v

theorem quad_FI {n:ℕ} (ρ:ℝ) (v:Fin n→ℂ) :
    quadRe ((-(ρ:ℂ)) • (1:Matrix (Fin n) (Fin n) ℂ)) v= -ρ*(star v ⬝ᵥ v).re := by
  unfold quadRe
  rw [smul_mulVec,one_mulVec,dotProduct_smul]
  simp [Complex.mul_re]

theorem injective_chamber (Q:Quiver) (ρ:ℕ→ℝ) (N:ℕ)
    (hρ:∀ k,0<k → k<N → 0<ρ k) (hf:flat Q N) (hd:chamFlat Q ρ N) :
    ∀k<N,Function.Injective (fun v:Fin k→ℂ=>Q.up k *ᵥ v) := by
  intro k
  induction k with
  | zero =>
    intro _ x y h
    exact Subsingleton.elim x y
  | succ k ih =>
    intro hk
    have hI := ih (Nat.lt_of_succ_lt hk)
    have hker : ∀v:Fin (k+1)→ℂ,Q.up (k+1)*ᵥv=0 → v=0 := by
      intro v hv
      have hC := congrArg (fun M:Matrix (Fin (k+1)) (Fin (k+1)) ℂ=>M*ᵥv) (hf (k+1) hk)
      change (Q.down (k+1)*Q.up (k+1))*ᵥv=(Q.up k*Q.down k)*ᵥv at hC
      simp only [←mulVec_mulVec,hv,mulVec_zero] at hC
      have hB : Q.down k*ᵥv=0 := hI (by change Q.up k*ᵥ(Q.down k*ᵥv)=Q.up k*ᵥ 0; rw [mulVec_zero,←hC])
      have hR := congrArg (fun M=>quadRe M v) (hd k hk)
      rw [quad_add,quad_sub,quad_sub,quad_gram,quad_gram,quad_other_gram,quad_other_gram,
        quad_FI,hB,hv] at hR
      simp only [star_zero,dotProduct_zero,Complex.zero_re,sub_zero] at hR
      by_contra hn
      have h1 := quad_self_nonneg ((Q.up k)ᴴ*ᵥv)
      have h2 := quad_self_nonneg ((Q.down (k+1))ᴴ*ᵥv)
      have hnρ := hρ (k+1) (Nat.succ_pos _) hk
      have hp:=quad_self_pos hn
      nlinarith
    intro x y hxy
    change Q.up (k+1)*ᵥx=Q.up (k+1)*ᵥy at hxy
    have h : Q.up (k+1)*ᵥ(x-y)=0 := by rw [mulVec_sub,hxy,sub_self]
    exact sub_eq_zero.mp (hker (x-y) h)

#print axioms injective_chamber
end AdS5CFT4.Localization.WallHiggs
