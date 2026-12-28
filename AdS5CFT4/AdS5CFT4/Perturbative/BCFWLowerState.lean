import AdS5CFT4.Perturbative.BCFWMHVResidue
import AdS5CFT4.Perturbative.BCFWBerezinSew
/-! # Genuine smaller MHV multiplet sewn to the three-point channel.
The remaining amplitude has m+2 external legs: its first leg is the
on-shell internal momentum with λ_P=λ₁, followed by original legs
2,...,last. Its actual Ward eight-form is embedded linearly into the
direct sum of the original external odd space and the four internal
generators. Contracting the three-point anti-MHV odd delta then
reconstructs the actual original shifted eight-form. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BCFW
open Finset AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual
open Berezin
def lowerU (m:ℕ) (u:Fin (m+3)→Weyl):Fin (m+2)→Weyl:=fun k=>u k.succ
def lowerEmbed (m:ℕ):Ward.LegVector (m+2)→ₗ[ℂ]W (Ward.LegVector (m+3)) where
  toFun w:=(fun ka=>if H:1<ka.1.val then w (⟨ka.1.val-1,by omega⟩,ka.2) else 0,fun a=>w (0,a))
  map_add' x y:=by
    apply Prod.ext
    · funext ka
      by_cases H:1<ka.1.val <;>simp [H]
    · rfl
  map_smul' r x:=by
    apply Prod.ext
    · funext ka
      by_cases H:1<ka.1.val <;>simp [H]
    · rfl
def daughterF (m:ℕ) (u:Fin (m+3)→Weyl) (a:Fin 4):Ward.LegVector (m+3):=
  collinearT m u•eta 0 a+eta 1 a
theorem daughterF_read (m:ℕ) (u:Fin (m+3)→Weyl) (a b:Fin 4) (k:Fin (m+3)):
    daughterF m u a (k,b)=
      (if k=0∧b=a then collinearT m u else 0)+(if k=1∧b=a then 1 else 0):=by
  by_cases K:k=0 <;>by_cases L:k=1 <;>by_cases B:b=a <;>simp [daughterF,eta,Pi.single_apply,K,L,B]
theorem lowerEmbed_internal (m:ℕ) (u:Fin (m+3)→Weyl) (α:Fin 2) (a b:Fin 4):
    (lowerEmbed m (Ward.qVector (lowerU m u) α a)).2 b=if b=a then u 1 α else 0:=by
  rfl
theorem lowerF_sum (m:ℕ) (u:Fin (m+3)→Weyl) (α:Fin 2) (a b:Fin 4) (k:Fin (m+3)):
    (∑c:Fin 4,(lowerEmbed m (Ward.qVector (lowerU m u) α a)).2 c • daughterF m u c) (k,b)=
      (u 1 α)*daughterF m u a (k,b):=by
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,lowerEmbed_internal]
  simp [ite_mul]
theorem lower_substituted (m:ℕ) (u:Fin (m+3)→Weyl) (B:edgeB m u≠0) (U:u 1 0≠0) (α:Fin 2) (a:Fin 4):
    substGen (daughterF m u) (lowerEmbed m (Ward.qVector (lowerU m u) α a))=
      (Ward.qVector (shiftU u 0 (Fin.last (m+2)) (poleZ m u)) α a,0):=by
  apply Prod.ext
  · funext ⟨k,b⟩
    change (lowerEmbed m (Ward.qVector (lowerU m u) α a)).1 (k,b)+
      (∑c:Fin 4,(lowerEmbed m (Ward.qVector (lowerU m u) α a)).2 c • daughterF m u c) (k,b)=_
    rw [lowerF_sum,daughterF_read]
    have P:adj m u (poleZ m u) 0 α=collinearT m u*u 1 α:=congrFun (actual_pole_collinear m u B U) α
    rw [adj_zero] at P
    by_cases K:k=0
    · subst k
      simp [lowerEmbed,Ward.qVector,shiftU]
      by_cases H:b=a <;>simp [H] <;>linear_combination -P
    · by_cases L:k=1
      · subst k
        simp [lowerEmbed,Ward.qVector,shiftU,K]
      · have J:1<k.val:=by
          have K':k.val≠0:=fun E=>K (Fin.ext E)
          have L':k.val≠1:=fun E=>L (Fin.ext E)
          omega
        have E:(⟨k.val-1,by omega⟩:Fin (m+2)).succ=k:=Fin.ext (by simp;omega)
        simp [lowerEmbed,J,Ward.qVector,lowerU,K,L,shiftU,Nat.sub_add_cancel (show 1≤k.val by omega)]
  · rfl
theorem actual_lower_sewing (m:ℕ) (u:Fin (m+3)→Weyl) (B:edgeB m u≠0) (U:u 1 0≠0):
    ExteriorAlgebra.map (LinearMap.fst ℂ (Ward.LegVector (m+3)) RVector)
      (read4 (D (daughterF m u)*ExteriorAlgebra.map (lowerEmbed m) (Ward.delta8 (lowerU m u))))=
      Ward.delta8 (shiftU u 0 (Fin.last (m+2)) (poleZ m u)):=by
  unfold Ward.delta8
  rw [ExteriorAlgebra.map_apply_ιMulti]
  rw [actual_sewing]
  rw [ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i
  unfold Ward.qFactors
  exact congrArg Prod.fst (lower_substituted m u B U _ _)
end AdS5CFT4.Perturbative.BCFW
#print axioms AdS5CFT4.Perturbative.BCFW.actual_lower_sewing
