import AdS5CFT4.Perturbative.DualGrassmannClosure
/-! # Actual supersymmetric complex BCFW shift.
The shift uses the original independent Weyl spinors and the single
leg exterior algebra, not independent symbols for supermomenta.
For i≠j, u_i→u_i+z u_j, v_j→v_j−z v_i,
η_j→η_j−zη_i. Both Ward totals and the whole true degree-eight
Grassmann numerator are exactly preserved. This is the algebraic
shift prerequisite; no interacting recursion theorem is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BCFW
open Finset AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual
variable {n:ℕ}
def shiftU (u:Fin n→Weyl) (i j:Fin n) (z:ℂ):Fin n→Weyl:=
  fun k α=>u k α+(if k=i then z*u j α else 0)
def shiftV (v:Fin n→Weyl) (i j:Fin n) (z:ℂ):Fin n→Weyl:=
  fun k α=>v k α-(if k=j then z*v i α else 0)
theorem actual_shift_momentum (u v:Fin n→Weyl) (i j:Fin n) (H:i≠j)
    (z:ℂ) (k:Fin n) (α d:Fin 2):
    momentum (shiftU u i j z k) (shiftV v i j z k) α d =
      momentum (u k) (v k) α d+
      (if k=i then z*u j α*v i d else 0)-
      (if k=j then z*u j α*v i d else 0):=by
  by_cases I:k=i
  · subst k
    simp [momentum,shiftU,shiftV,H]
    ring
  · by_cases J:k=j
    · subst k
      simp [momentum,shiftU,shiftV,H.symm]
      ring
    · simp [momentum,shiftU,shiftV,I,J]
theorem actual_totalP (u v:Fin n→Weyl) (i j:Fin n) (H:i≠j)
    (z:ℂ) (α d:Fin 2):
    Ward.totalP (shiftU u i j z) (shiftV v i j z) α d=Ward.totalP u v α d:=by
  unfold Ward.totalP
  simp only [actual_shift_momentum u v i j H z,sum_sub_distrib,sum_add_distrib]
  simp
theorem shifted_null (u v:Fin n→Weyl) (i j:Fin n) (z:ℂ) (k:Fin n):
    (mom (shiftU u i j z k) (shiftV v i j z k)).det=0:=null_mom _ _
/-- Actual generator shear on the coefficient space of the single exterior
algebra. The j generator sends an i component −z. -/
def shiftEta (i j:Fin n) (z:ℂ):Ward.LegVector n→ₗ[ℂ]Ward.LegVector n where
  toFun w:=fun ka=>w ka-(if ka.1=i then z*w (j,ka.2) else 0)
  map_add' x y:=by
    ext ⟨k,a⟩
    by_cases K:k=i <;>simp [K] <;>ring
  map_smul' r x:=by
    ext ⟨k,a⟩
    by_cases K:k=i <;>simp [K] <;>ring
theorem shiftEta_comp (i j:Fin n) (H:i≠j) (z:ℂ) (w:Ward.LegVector n):
    shiftEta i j (-z) (shiftEta i j z w)=w:=by
  ext ⟨k,a⟩
  by_cases K:k=i
  · simp [shiftEta,K,H.symm]
  · simp [shiftEta,K]
theorem actual_qVector (u:Fin n→Weyl) (i j:Fin n) (H:i≠j)
    (z:ℂ) (α:Fin 2) (a:Fin 4):
    shiftEta i j z (Ward.qVector (shiftU u i j z) α a)=Ward.qVector u α a:=by
  ext ⟨k,b⟩
  by_cases K:k=i <;>by_cases B:b=a <;>simp [shiftEta,Ward.qVector,shiftU,K,B,H.symm]
theorem actual_delta8 (u:Fin n→Weyl) (i j:Fin n) (H:i≠j) (z:ℂ):
    ExteriorAlgebra.map (shiftEta i j z) (Ward.delta8 (shiftU u i j z))=Ward.delta8 u:=by
  unfold Ward.delta8
  rw [ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext k
  exact actual_qVector u i j H z _ _
theorem actual_shifted_Ward (u v:Fin n→Weyl) (i j:Fin n) (H:i≠j) (z:ℂ)
    (P:∀α d,Ward.totalP u v α d=0) (α:Fin 2) (a:Fin 4) (C:ℂ):
    Ward.totalQ (shiftU u i j z) α a (C•Ward.delta8 (shiftU u i j z))=0∧
    Ward.totalQbar (shiftV v i j z) α a (C•Ward.delta8 (shiftU u i j z))=0:=
  Ward.dressed_ward _ _ (fun α d=>(actual_totalP u v i j H z α d).trans (P α d)) C α α a a
end AdS5CFT4.Perturbative.BCFW
#print axioms AdS5CFT4.Perturbative.BCFW.actual_totalP
#print axioms AdS5CFT4.Perturbative.BCFW.actual_delta8
#print axioms AdS5CFT4.Perturbative.BCFW.actual_shifted_Ward
