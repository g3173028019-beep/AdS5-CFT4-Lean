import AdS5CFT4.Localization.WallHiggsFIInjective
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! From literal injective triangular arrows construct the complete
flavor flag. Its dimensions are genuine ranges, and the complex
moment map lowers this flag, the Springer incidence condition. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix

abbrev Node (k:ℕ) := Fin k→ℂ

structure FlagFrame (Q:Quiver) (N:ℕ) where
  E : ∀k:ℕ,k≤N → Node k→ₗ[ℂ]Node N
  inj : ∀k hk,Function.Injective (E k hk)
  top : E N le_rfl=LinearMap.id
  inc : ∀k (h:k<N),(E (k+1) (by omega)).comp (Q.up k).mulVecLin=E k (Nat.le_of_lt h)
  inter : ∀k hk,(moment Q N).mulVecLin.comp (E k hk)=(E k hk).comp (moment Q k).mulVecLin

theorem moment_up (Q:Quiver) (N k:ℕ) (h:flat Q N) (hk:k<N) :
    (moment Q (k+1)).mulVecLin.comp (Q.up k).mulVecLin =
      (Q.up k).mulVecLin.comp (moment Q k).mulVecLin := by
  rw [←Matrix.mulVecLin_mul,←Matrix.mulVecLin_mul]
  change ((Q.up k*Q.down k)*Q.up k).mulVecLin=_
  rw [Matrix.mul_assoc,h k hk]

noncomputable def oneFlag (Q:Quiver) : FlagFrame Q 0 where
  E := fun k hk=>by
    have h:k=0:=by omega
    subst k
    exact LinearMap.id
  inj := fun k hk=>by
    have h:k=0:=by omega
    subst k
    exact Function.injective_id
  top := rfl
  inc := fun k h=>by omega
  inter := fun k hk=>by
    have h:k=0:=by omega
    subst k
    simp

noncomputable def extendFrame {Q:Quiver} {N:ℕ} (F:FlagFrame Q N)
    (hI:Function.Injective (Q.up N).mulVecLin) (hf:flat Q (N+1)) :
    FlagFrame Q (N+1) := by
  let G (k:ℕ) (hk:k≤N+1) : Node k→ₗ[ℂ]Node (N+1) :=
    if h:k≤N then (Q.up N).mulVecLin.comp (F.E k h)
    else by
      have he:k=N+1:=by omega
      subst k
      exact LinearMap.id
  have Gprev (k:ℕ) (hk:k≤N) : G k (by omega)=(Q.up N).mulVecLin.comp (F.E k hk) := by
    simp [G,hk]
  have Gtop : G (N+1) le_rfl=LinearMap.id := by simp [G]
  refine ⟨G,?_,Gtop,?_,?_⟩
  · intro k hk
    by_cases h:k≤N
    · rw [Gprev k h]
      exact hI.comp (F.inj k h)
    · have he:k=N+1:=by omega
      subst k
      rw [Gtop]
      exact Function.injective_id
  · intro k hk
    by_cases h:k<N
    · rw [Gprev (k+1) (by omega),Gprev k (by omega),LinearMap.comp_assoc,F.inc k h]
    · have he:k=N:=by omega
      subst k
      rw [Gtop,Gprev N le_rfl,F.top,LinearMap.id_comp,LinearMap.comp_id]
  · intro k hk
    by_cases h:k≤N
    · rw [Gprev k h,←LinearMap.comp_assoc,moment_up Q (N+1) N hf (Nat.lt_succ_self _),
        LinearMap.comp_assoc,F.inter k h,←LinearMap.comp_assoc]
    · have he:k=N+1:=by omega
      subst k
      rw [Gtop,LinearMap.id_comp,LinearMap.comp_id]

noncomputable def buildFrame (Q:Quiver) (N:ℕ)
    (hf:flat Q N) (hI:∀k<N,Function.Injective (Q.up k).mulVecLin) : FlagFrame Q N := by
  induction N with
  | zero => exact oneFlag Q
  | succ N ih =>
    exact extendFrame (ih (fun k hk=>hf k (by omega)) (fun k hk=>hI k (by omega)))
      (hI N (Nat.lt_succ_self N)) hf

noncomputable def chamberFrame (Q:Quiver) (ρ:ℕ→ℝ) (N:ℕ)
    (hρ:∀k,0<k → k<N → 0<ρ k) (hf:flat Q N) (hd:chamFlat Q ρ N) :
    FlagFrame Q N :=
  buildFrame Q N hf (injective_chamber Q ρ N hρ hf hd)

theorem frame_dim {Q:Quiver} {N:ℕ} (F:FlagFrame Q N) (k:ℕ) (hk:k≤N) :
    Module.finrank ℂ (LinearMap.range (F.E k hk))=k := by
  rw [LinearMap.finrank_range_of_inj (F.inj k hk)]
  simp [Node]

theorem frame_inc {Q:Quiver} {N:ℕ} (F:FlagFrame Q N) (k:ℕ) (hk:k<N) :
    LinearMap.range (F.E k (Nat.le_of_lt hk)) ≤ LinearMap.range (F.E (k+1) (by omega)) := by
  rw [←F.inc k hk]
  exact LinearMap.range_comp_le_range _ _

theorem frame_lower {Q:Quiver} {N:ℕ} (F:FlagFrame Q N) (k:ℕ) (hk:k<N) :
    (moment Q N).mulVecLin.comp (F.E (k+1) (by omega)) =
      (F.E k (Nat.le_of_lt hk)).comp (Q.down k).mulVecLin := by
  rw [F.inter,show moment Q (k+1)=Q.up k*Q.down k from rfl,Matrix.mulVecLin_mul,
    ←LinearMap.comp_assoc,F.inc k hk]

theorem frame_springer {Q:Quiver} {N:ℕ} (F:FlagFrame Q N) (k:ℕ) (hk:k<N) :
    Submodule.map (moment Q N).mulVecLin (LinearMap.range (F.E (k+1) (by omega))) ≤
      LinearMap.range (F.E k (Nat.le_of_lt hk)) := by
  rw [←LinearMap.range_comp,frame_lower F k hk]
  exact LinearMap.range_comp_le_range _ _

#print axioms chamberFrame
#print axioms frame_dim
#print axioms frame_springer
end AdS5CFT4.Localization.WallHiggs
