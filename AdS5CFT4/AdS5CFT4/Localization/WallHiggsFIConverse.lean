import AdS5CFT4.Localization.WallHiggsFIFlag

/-! Complex converse to the real-FI chamber incidence: any complete
flag frame lowered by M reconstructs actual complex flat quiver
arrows. The converse existence of real-FI Hermitian representatives
is kept separate from this exact complex reconstruction. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix

structure IncidenceFrame (N:ℕ) (M:Matrix (Fin N) (Fin N) ℂ) where
  E : ∀k:ℕ,k≤N → Node k→ₗ[ℂ]Node N
  inj : ∀k hk,Function.Injective (E k hk)
  top : E N le_rfl=LinearMap.id
  inc : ∀k (h:k<N),LinearMap.range (E k (Nat.le_of_lt h)) ≤
    LinearMap.range (E (k+1) (by omega))
  low : ∀k (h:k<N),LinearMap.range (M.mulVecLin.comp (E (k+1) (by omega))) ≤
    LinearMap.range (E k (Nat.le_of_lt h))

noncomputable def incidenceOfFrame {Q:Quiver} {N:ℕ} (F:FlagFrame Q N) :
    IncidenceFrame N (moment Q N) where
  E:=F.E
  inj:=F.inj
  top:=F.top
  inc:=frame_inc F
  low:=fun k h=>by rw [frame_lower F k h];exact LinearMap.range_comp_le_range _ _

noncomputable def through {u v w:ℕ} (A:Node u→ₗ[ℂ]Node w) (hA:Function.Injective A)
    (B:Node v→ₗ[ℂ]Node w) (hB:LinearMap.range B≤LinearMap.range A) :
    Node v→ₗ[ℂ]Node u :=
  (LinearEquiv.ofInjective A hA).symm.toLinearMap.comp (B.codRestrict (LinearMap.range A)
    (fun b=>hB ⟨b,rfl⟩))

theorem through_exact {u v w:ℕ} (A:Node u→ₗ[ℂ]Node w) (hA:Function.Injective A)
    (B:Node v→ₗ[ℂ]Node w) (hB:LinearMap.range B≤LinearMap.range A) :
    A.comp (through A hA B hB)=B := by
  apply LinearMap.ext
  intro b
  change A ((LinearEquiv.ofInjective A hA).symm ⟨B b,hB ⟨b,rfl⟩⟩)=B b
  exact congrArg Subtype.val ((LinearEquiv.ofInjective A hA).apply_symm_apply ⟨B b,hB ⟨b,rfl⟩⟩)

noncomputable def reconstructed {N:ℕ} {M:Matrix (Fin N) (Fin N) ℂ} (F:IncidenceFrame N M) : Quiver where
  up := fun k=>if h:k<N then
    (through (F.E (k+1) (by omega)) (F.inj (k+1) (by omega))
      (F.E k (Nat.le_of_lt h)) (F.inc k h)).toMatrix' else 0
  down := fun k=>if h:k<N then
    (through (F.E k (Nat.le_of_lt h)) (F.inj k (Nat.le_of_lt h))
      (M.mulVecLin.comp (F.E (k+1) (by omega))) (F.low k h)).toMatrix' else 0

theorem rec_up {N:ℕ} {M:Matrix (Fin N) (Fin N) ℂ} (F:IncidenceFrame N M)
    (k:ℕ) (hk:k<N) :
    (F.E (k+1) (by omega)).comp ((reconstructed F).up k).mulVecLin=F.E k (Nat.le_of_lt hk) := by
  unfold reconstructed; simp only [dif_pos hk,LinearMap.mulVecLin_toMatrix']; exact through_exact ..

theorem rec_down {N:ℕ} {M:Matrix (Fin N) (Fin N) ℂ} (F:IncidenceFrame N M)
    (k:ℕ) (hk:k<N) :
    (F.E k (Nat.le_of_lt hk)).comp ((reconstructed F).down k).mulVecLin=
      M.mulVecLin.comp (F.E (k+1) (by omega)) := by
  unfold reconstructed; simp only [dif_pos hk,LinearMap.mulVecLin_toMatrix']; exact through_exact ..

theorem rec_moment {N:ℕ} {M:Matrix (Fin N) (Fin N) ℂ} (F:IncidenceFrame N M)
    (k:ℕ) (hk:k≤N) :
    (F.E k hk).comp (moment (reconstructed F) k).mulVecLin=M.mulVecLin.comp (F.E k hk) := by
  cases k with
  | zero =>
    exact Subsingleton.elim _ _
  | succ k =>
    change (F.E (k+1) hk).comp (((reconstructed F).up k)*((reconstructed F).down k)).mulVecLin=_
    rw [Matrix.mulVecLin_mul,←LinearMap.comp_assoc,rec_up F k (by omega),rec_down F k (by omega)]

theorem reconstructed_flat {N:ℕ} {M:Matrix (Fin N) (Fin N) ℂ} (F:IncidenceFrame N M) :
    flat (reconstructed F) N := by
  intro k hk
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_mul]
  have H : (F.E k (Nat.le_of_lt hk)).comp (((reconstructed F).down k).mulVecLin.comp
      ((reconstructed F).up k).mulVecLin)=
        (F.E k (Nat.le_of_lt hk)).comp (moment (reconstructed F) k).mulVecLin := by
    rw [←LinearMap.comp_assoc,rec_down F k hk,LinearMap.comp_assoc,rec_up F k hk,rec_moment F k (Nat.le_of_lt hk)]
  apply LinearMap.ext
  intro v
  have hv := LinearMap.congr_fun H v
  exact F.inj k (Nat.le_of_lt hk) hv

theorem reconstructed_moment {N:ℕ} {M:Matrix (Fin N) (Fin N) ℂ} (F:IncidenceFrame N M) :
    moment (reconstructed F) N=M := by
  have H:=rec_moment F N le_rfl
  rw [F.top,LinearMap.id_comp,LinearMap.comp_id] at H
  exact Matrix.mulVecLin_injective H

theorem reconstructed_injective {N:ℕ} {M:Matrix (Fin N) (Fin N) ℂ} (F:IncidenceFrame N M)
    (k:ℕ) (hk:k<N) : Function.Injective ((reconstructed F).up k).mulVecLin := by
  intro x y hxy
  apply F.inj k (Nat.le_of_lt hk)
  rw [←rec_up F k hk]
  exact congrArg (F.E (k+1) (by omega)) hxy

theorem realFI_incidence (Q:Quiver) (ρ:ℕ→ℝ) (N:ℕ)
    (hρ:∀k,0<k→k<N→0<ρ k) (hf:flat Q N) (hd:chamFlat Q ρ N) :
    Nonempty (IncidenceFrame N (moment Q N)) :=
  ⟨incidenceOfFrame (chamberFrame Q ρ N hρ hf hd)⟩

theorem incidence_complex_iff (N:ℕ) (M:Matrix (Fin N) (Fin N) ℂ) :
    Nonempty (IncidenceFrame N M) ↔
      ∃Q:Quiver,flat Q N ∧ moment Q N=M ∧
        ∀k<N,Function.Injective (Q.up k).mulVecLin := by
  constructor
  · rintro ⟨F⟩
    exact ⟨reconstructed F,reconstructed_flat F,reconstructed_moment F,reconstructed_injective F⟩
  · rintro ⟨Q,hf,rfl,hI⟩
    exact ⟨incidenceOfFrame (buildFrame Q N hf hI)⟩

#print axioms reconstructed_flat
#print axioms realFI_incidence
#print axioms incidence_complex_iff
end AdS5CFT4.Localization.WallHiggs
