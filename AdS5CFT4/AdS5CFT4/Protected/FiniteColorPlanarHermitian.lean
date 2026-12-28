import AdS5CFT4.Protected.FiniteColorPlanarPhysicalBound
import Mathlib.LinearAlgebra.Matrix.Hermitian
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset Matrix Equiv
open scoped Classical BigOperators
lemma actual_planar_conj_reverse_imp {n:ℕ}(p q:PN n)(r s:Fin n):
 r=p s ∧ conjugatedJoin p r s=q → s=q r ∧ conjugatedJoin q s r=p:=by
 rintro ⟨h,E⟩
 have J:=adjacent_join p r s h
 have Q:graphSwap p r s=q:=by
   change graphSwap (joinTarget p r s) r s=q at E
   rwa [J] at E
 have H:s=q r:=by
   rw [←Q]
   change s=Equiv.swap r s (p (Equiv.swap r s r))
   rw [Equiv.swap_apply_left,←h,Equiv.swap_apply_left]
 refine ⟨H,?_⟩
 change graphSwap (joinTarget q s r) s r=p
 rw [adjacent_join q s r H,←graph_swap_comm q r s,←Q,graph_swap_invol]
lemma actual_planar_conj_reverse {n:ℕ}(p q:PN n)(r s:Fin n):
 (r=p s ∧ conjugatedJoin p r s=q)↔(s=q r ∧ conjugatedJoin q s r=p):=
 ⟨actual_planar_conj_reverse_imp p q r s,actual_planar_conj_reverse_imp q p s r⟩
variable {m:ℕ}
lemma actual_planar_mark_direct(p:PN (m+2))(rev:Bool)(e:ScalarMark m)(h:scalarRouteSelect true p rev e):scalarMarkStep rev false p e=p:=by
 change (scalarMarkPair rev e).1=p (scalarMarkPair rev e).2 at h
 change joinTarget p (scalarMarkPair rev e).1 (scalarMarkPair rev e).2=p
 exact adjacent_join p _ _ h
lemma actual_planar_direct_sym(q p:PN (m+2))(rev:Bool):scalarSelectedCount true rev false q p=scalarSelectedCount true rev false p q:=by
 by_cases E:q=p
 · subst q;rfl
 unfold scalarSelectedCount
 apply sum_congr rfl;intro e _
 have A:¬(scalarRouteSelect true p rev e ∧ scalarMarkStep rev false p e=q):=by rintro ⟨h,J⟩;exact E (J.symm.trans (actual_planar_mark_direct p rev e h))
 have B:¬(scalarRouteSelect true q rev e ∧ scalarMarkStep rev false q e=p):=by rintro ⟨h,J⟩;exact E ((J.symm.trans (actual_planar_mark_direct q rev e h)).symm)
 simp only [if_neg A,if_neg B]
lemma actual_planar_conj_rev(q p:PN (m+2))(rev:Bool):scalarSelectedCount true rev true q p=scalarSelectedCount true (!rev) true p q:=by
 unfold scalarSelectedCount
 apply sum_congr rfl;intro e _
 have E:(scalarRouteSelect true p rev e ∧ scalarMarkStep rev true p e=q)↔(scalarRouteSelect true q (!rev) e ∧ scalarMarkStep (!rev) true q e=p):=by
   rcases e with ⟨r,j⟩
   cases rev with
   |false=>exact actual_planar_conj_reverse p q r (secondSlot r j)
   |true=>exact actual_planar_conj_reverse p q (secondSlot r j) r
 by_cases H:scalarRouteSelect true p rev e ∧ scalarMarkStep rev true p e=q
 · simp only [if_pos H,if_pos (E.mp H)]
 · simp only [if_neg H,if_neg (fun J=>H (E.mpr J))]
theorem actual_scalar_planar_coeff_sym(q p:PN (m+2)):scalarMarkedCoeff true q p=scalarMarkedCoeff true p q:=by
 unfold scalarMarkedCoeff
 rw [actual_planar_direct_sym q p false,actual_planar_direct_sym q p true,actual_planar_conj_rev q p false,actual_planar_conj_rev q p true]
 simp only [Bool.not_false,Bool.not_true];ring
lemma actual_scalar_coeff_real(adj:Bool)(q p:PN (m+2)):star (scalarMarkedCoeff adj q p)=scalarMarkedCoeff adj q p:=by
 unfold scalarMarkedCoeff
 change (starRingEnd ℂ) (_-_+(_-_))=_
 simp only [map_add,map_sub,map_natCast]
def scalarPlanarMatrix(m:ℕ):Matrix (PN (m+2)) (PN (m+2)) ℂ:=scalarMarkedCoeff true
theorem actual_scalar_planar_hermitian(m:ℕ):(scalarPlanarMatrix m).IsHermitian:=by
 apply Matrix.IsHermitian.ext;intro i j
 change star (scalarMarkedCoeff true j i)=scalarMarkedCoeff true i j
 rw [actual_scalar_coeff_real,actual_scalar_planar_coeff_sym]
#print axioms actual_planar_conj_reverse
#print axioms actual_scalar_planar_coeff_sym
#print axioms actual_scalar_planar_hermitian
end AdS5CFT4.SUSY.FullMixed
