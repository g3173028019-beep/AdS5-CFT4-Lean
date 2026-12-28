import AdS5CFT4.Localization.WallHiggsFIRankTwoScale

/-! For rank two, every Springer incidence pair has an actual
strict-real-FI representative. The explicit scalar rescaling keeps
the original flavor moment and the chosen flag line, even at M=0. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix

noncomputable def twoScale (Q:Quiver) (a:ℝ) : Quiver where
  up:=fun k=>if k=1 then (a:ℂ)•Q.up k else Q.up k
  down:=fun k=>if k=1 then ((a⁻¹:ℝ):ℂ)•Q.down k else Q.down k

theorem empty_step_moment (Q:Quiver) : moment Q 1=0 := by
  ext i j
  change (Q.up 0*Q.down 0) i j=0
  simp [Matrix.mul_apply]

theorem twoScale_moment (Q:Quiver) {a:ℝ} (ha:0<a) :
    moment (twoScale Q a) 2=moment Q 2 := by
  change (twoScale Q a).up 1*(twoScale Q a).down 1=Q.up 1*Q.down 1
  simp only [twoScale,ite_true]
  exact inverse_scaled_pair _ _ _ ha

theorem twoScale_flat (Q:Quiver) {a:ℝ} (ha:0<a) (h:flat Q 2) :
    flat (twoScale Q a) 2 := by
  intro k hk
  have hs:k=0∨k=1:=by omega
  rcases hs with rfl|rfl
  · ext i
    exact Fin.elim0 i
  · rw [empty_step_moment]
    simp only [twoScale,ite_true]
    rw [smul_mul,Matrix.mul_smul,smul_smul,mul_comm]
    simp [ne_of_gt ha,Complex.ofReal_ne_zero.mpr (ne_of_gt ha),
      show Q.down 1*Q.up 1=0 from (h 1 (by decide)).trans (empty_step_moment Q)]

theorem twoScale_cham (Q:Quiver) {a ρ:ℝ}
    (H : -((a:ℂ)•Q.up 1)ᴴ*((a:ℂ)•Q.up 1)+
      (((a⁻¹:ℝ):ℂ)•Q.down 1)*((((a⁻¹:ℝ):ℂ)•Q.down 1)ᴴ) =
        (-(ρ:ℂ)) • (1:Matrix (Fin 1) (Fin 1) ℂ)) :
    chamFlat (twoScale Q a) (fun _=>ρ) 2 := by
  intro k hk
  have hs:k=0:=by omega
  subst k
  have h0 : (twoScale Q a).up 0*((twoScale Q a).up 0)ᴴ=0 := by
    ext i j; simp [Matrix.mul_apply]
  have h1 : ((twoScale Q a).down 0)ᴴ*(twoScale Q a).down 0=0 := by
    ext i j; simp [Matrix.mul_apply]
  rw [h0,h1,sub_zero,zero_sub]
  simpa [twoScale,Matrix.neg_mul] using H

theorem twoScale_line (Q:Quiver) {a:ℝ} (ha:0<a) :
    LinearMap.range ((twoScale Q a).up 1).mulVecLin=LinearMap.range (Q.up 1).mulVecLin := by
  have hA : ((twoScale Q a).up 1).mulVecLin=(a:ℂ)•(Q.up 1).mulVecLin := by
    apply LinearMap.ext
    intro x
    change ((a:ℂ)•Q.up 1)*ᵥx=(a:ℂ)•(Q.up 1*ᵥx)
    rw [smul_mulVec]
  rw [hA]
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    exact ⟨(a:ℂ)•x,by change Q.up 1 *ᵥ ((a:ℂ)•x)=(a:ℂ)•(Q.up 1*ᵥx);rw [mulVec_smul]⟩
  · rintro y ⟨x,rfl⟩
    refine ⟨((a:ℂ)⁻¹)•x,?_⟩
    change (a:ℂ)•(Q.up 1*ᵥ((a:ℂ)⁻¹•x))=Q.up 1*ᵥx
    rw [mulVec_smul,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt ha)),one_smul]

theorem actual_rank_two_incidence {M:Matrix (Fin 2) (Fin 2) ℂ}
    (F:IncidenceFrame 2 M) {ρ:ℝ} (hρ:0<ρ) :
    ∃Q:Quiver,flat Q 2 ∧ chamFlat Q (fun _=>ρ) 2 ∧ moment Q 2=M ∧
      LinearMap.range (Q.up 1).mulVecLin=LinearMap.range (F.E 1 (by decide)) := by
  let Q:=reconstructed F
  have hI : Function.Injective (Q.up 1).mulVecLin := reconstructed_injective F 1 (by decide)
  obtain ⟨a,ha,H⟩:=actual_rank_two_balance (Q.up 1) (Q.down 1) hI hρ
  refine ⟨twoScale Q a,twoScale_flat Q ha (reconstructed_flat F),
    twoScale_cham Q H,(twoScale_moment Q ha).trans (reconstructed_moment F),?_⟩
  rw [twoScale_line Q ha]
  have H:=rec_up F 1 (by decide)
  simp_rw [F.top,LinearMap.id_comp] at H
  exact congrArg LinearMap.range H

#print axioms actual_rank_two_incidence
end AdS5CFT4.Localization.WallHiggs
