import AdS5CFT4.SUSY.FullMixedSUWordCut
import AdS5CFT4.SUSY.FullMixedWordHamiltonian
/-! Projected input color delta disappears inside each
literal commutator color tensor. This is not an assumption
that the projected letters retain the U(N) CAR. The two
extra center terms are exactly annihilated by the source. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Matrix Finset
open SL2Finite (Ix Mat E PE color)
open scoped Classical BigOperators

private def coord {N : ℕ} (r : Ix N) : Mat N ℂ→ₗ[ℂ] ℂ where
  toFun A := A r.1 r.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma unit_coordinate {N : ℕ} (r p : Ix N) :
    (E r:Mat N ℂ) p.1 p.2=if r=p then 1 else 0 := by
  rcases r with ⟨i,j⟩
  rcases p with ⟨k,l⟩
  simp [E,Matrix.single,Prod.mk.injEq,ite_and,eq_comm]

lemma projected_coordinate_symmetric {N : ℕ} (α : ℂ) (p q : Ix N) :
    (PE α p : Mat N ℂ) q.1 q.2=(PE α q : Mat N ℂ) p.1 p.2 := by
  have t(r:Ix N) : trace (E r:Mat N ℂ)=if r.1=r.2 then 1 else 0 := by
    rcases r with ⟨i,j⟩
    by_cases H:i=j
    · subst j;simp [E]
    · simp [E,Matrix.trace_single_eq_of_ne _ _ _ H,H]
  rw [PE,PE]
  simp only [Matrix.sub_apply,Matrix.smul_apply,unit_coordinate,t,smul_eq_mul,Matrix.one_apply]
  by_cases H:p=q
  · subst q;rfl
  · rw [if_neg H,if_neg (Ne.symm H)]
    ring

lemma color_projected_p {N : ℕ} (α : ℂ) (r s p₀ q : Ix N) :
    (∑ p:Ix N,(PE α p₀:Mat N ℂ) p.1 p.2*color r s p q)=color r s p₀ q := by
  have H:=project_slot_p α r s q (coord p₀)
  change (∑p:Ix N,color r s p q*(PE α p:Mat N ℂ) p₀.1 p₀.2)=
    ∑p:Ix N,color r s p q*(E p:Mat N ℂ) p₀.1 p₀.2 at H
  simp_rw [unit_coordinate,mul_ite,mul_one,mul_zero] at H
  rw [sum_ite_eq'] at H
  simpa only [projected_coordinate_symmetric α p₀,mul_comm,mem_univ,if_true] using H

lemma color_projected_q {N : ℕ} (α : ℂ) (r s p q₀ : Ix N) :
    (∑ q:Ix N,(PE α q₀:Mat N ℂ) q.1 q.2*color r s p q)=color r s p q₀ := by
  simp_rw [color_pair_swap r s p]
  exact color_projected_p α s r q₀ p

def suSewCreate {K L N : ℕ} (u : LPair K L) (p q : Ix N) : Op K L N :=
  ∑r:Ix N,∑s:Ix N,color r s p q • (suCreator u.1 r*suCreator u.2 s)

theorem suSew_p {K L N : ℕ} (α:ℂ) (u : LPair K L) (p₀ q : Ix N) :
    (∑p:Ix N,(PE α p₀:Mat N ℂ) p.1 p.2 • suSewCreate u p q)=suSewCreate u p₀ q := by
  unfold suSewCreate
  simp only [smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [←sum_smul,color_projected_p]

theorem suSew_q {K L N : ℕ} (α:ℂ) (u : LPair K L) (p q₀ : Ix N) :
    (∑q:Ix N,(PE α q₀:Mat N ℂ) q.1 q.2 • suSewCreate u p q)=suSewCreate u p q₀ := by
  unfold suSewCreate
  simp only [smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [←sum_smul,color_projected_q]

theorem su_sew_read {K L N : ℕ} (u : LPair K L) (i j k l : Fin N) :
    suSewCreate u (i,j) (k,l)=
      suCreator u.1 (k,j)*suCreator u.2 (i,l)+suCreator u.1 (i,l)*suCreator u.2 (k,j)-
      (if i=l then ∑x:Fin N,suCreator u.1 (x,j)*suCreator u.2 (k,x) else 0)-
      (if k=j then ∑x:Fin N,suCreator u.1 (i,x)*suCreator u.2 (x,l) else 0) :=
  measured_color_cut (fun r s=>suCreator u.1 r*suCreator u.2 s) i j k l

#print axioms color_projected_p
#print axioms suSew_p
#print axioms suSew_q
#print axioms su_sew_read
end AdS5CFT4.SUSY.FullMixed
