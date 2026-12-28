import AdS5CFT4.Localization.WallHiggsStretch
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! A true norm minimum over the entire fixed complex moment-map fiber
annihilates every Hermitian-projector component of the real moment map. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix Filter
open scoped Topology

def realMoment (Q : Quiver) (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
  Q.up k*(Q.up k)ᴴ - (Q.down k)ᴴ*Q.down k -
    (Q.up (k+1))ᴴ*Q.up (k+1) + Q.down (k+1)*(Q.down (k+1))ᴴ

noncomputable def growRead (Q : Quiver) (k : ℕ)
    (P : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) : ℝ :=
  projectionRead P (Q.up k*(Q.up k)ᴴ) +
    projectionRead P (Q.down (k+1)*(Q.down (k+1))ᴴ)

noncomputable def shrinkRead (Q : Quiver) (k : ℕ)
    (P : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) : ℝ :=
  projectionRead P ((Q.down k)ᴴ*Q.down k) +
    projectionRead P ((Q.up (k+1))ᴴ*Q.up (k+1))

theorem realMoment_projection (Q : Quiver) (k : ℕ)
    (P : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :
    projectionRead P (realMoment Q k) = growRead Q k P-shrinkRead Q k P := by
  simp [realMoment,projectionRead,growRead,shrinkRead,Matrix.mul_add,Matrix.mul_sub,
    Matrix.trace_add,Matrix.trace_sub]
  ring

theorem stretch_cost (Q : Quiver) {N k : ℕ} (hk : k+1<N)
    (P : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (hP : P*P=P) (hs : Pᴴ=P) (a : ℝ) :
    cost (gaugeNode Q k (stretch P a) (stretch P a⁻¹)) N-cost Q N =
      (a*a-1)*growRead Q k P+(a⁻¹*a⁻¹-1)*shrinkRead Q k P := by
  rw [gauge_cost Q hk,
    frob_stretch_left P hP hs, frob_stretch_right P hP hs,
    frob_stretch_right P hP hs,frob_stretch_left P hP hs]
  unfold growRead shrinkRead
  ring

theorem scalar_balance (u v : ℝ)
    (h : ∀ a>0, 0 ≤ (a*a-1)*u+(a⁻¹*a⁻¹-1)*v) : u=v := by
  let F := fun a : ℝ => (a*a-1)*u+(a⁻¹*a⁻¹-1)*v
  have hmin : IsLocalMin F 1 := by
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with a ha
    simpa [F] using h a ha
  have hId := hasDerivAt_id (1:ℝ)
  have hInv : HasDerivAt (fun a:ℝ=>a⁻¹) (-1) 1 := by
    simpa using (hasDerivAt_inv (show (1:ℝ)≠0 by norm_num))
  have hD0 : HasDerivAt F ((1*1+1*1)*u+((-1)*(1:ℝ)⁻¹+1⁻¹*(-1))*v) 1 := by
    exact (((hId.mul hId).sub_const 1).mul_const u).add
      (((hInv.mul hInv).sub_const 1).mul_const v)
  have he : (1*1+1*1)*u+((-1)*(1:ℝ)⁻¹+1⁻¹*(-1))*v=2*(u-v) := by norm_num; ring
  have hD : HasDerivAt F (2*(u-v)) 1 := he ▸ hD0
  have hz := hmin.hasDerivAt_eq_zero hD
  linarith

theorem projection_stationary {ζ : ℕ → ℂ} {N k : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    {x : State N} (hx : x∈fiber ζ N M)
    (hmin : ∀ y ∈ fiber ζ N M, ‖x‖^2≤‖y‖^2) (hk : k+1<N)
    (P : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (hP : P*P=P) (hs : Pᴴ=P) :
    projectionRead P (realMoment (inflate x) k)=0 := by
  have H : ∀ a>0, 0 ≤ (a*a-1)*growRead (inflate x) k P+
      (a⁻¹*a⁻¹-1)*shrinkRead (inflate x) k P := by
    intro a ha
    have hGH := stretch_inv P hP ha.ne'
    have hHG : stretch P a⁻¹*stretch P a=1 := by
      simpa only [inv_inv] using (stretch_inv P hP (inv_ne_zero ha.ne'))
    have hy := gauge_fiber hk hx (stretch P a) (stretch P a⁻¹) hHG hGH
    have hle := hmin _ hy
    rw [norm_inflate,norm_deflate] at hle
    have hd := sub_nonneg.mpr hle
    rw [stretch_cost (inflate x) hk P hP hs] at hd
    exact hd
  rw [realMoment_projection, scalar_balance _ _ H,sub_self]

#print axioms projection_stationary
end AdS5CFT4.Localization.WallHiggs
