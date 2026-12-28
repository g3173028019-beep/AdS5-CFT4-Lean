import AdS5CFT4.Moduli.CoulombDistanceIsometry
/-! Exact finite-rank geometric detection from physical masses:
an affine k-volume is read as the determinant of the corresponding
mass Gram minor. At least k+1 marked branes are required. The
six-dimensional detection bound is sharp already for seven branes. -/
noncomputable section
namespace AdS5CFT4.Moduli.DistanceGeometry
open AdS5CFT4.Moduli.StaticForce
open Finset
open scoped InnerProductSpace BigOperators
variable {N:ℕ}

theorem mass_minor_iff {g:ℝ}(gp:0<g)(x:Positions N)(o:Fin N)
    {k:ℕ}(a:Fin k→Fin N):
    ((massGram g x o).submatrix a a).det≠0 ↔ LinearIndependent ℝ (centered x o ∘ a):=by
  rw [actual_gram_matrix gp,Matrix.submatrix_gram,Matrix.det_gram_ne_zero_iff_linearIndependent]

theorem minimum_marked_brane_count {g:ℝ}(gp:0<g)(x:Positions N)(o:Fin N)
    {k:ℕ}(a:Fin k→Fin N)(h:((massGram g x o).submatrix a a).det≠0):
    k+1≤N:=by
  have L:=detected_independent gp x o a h
  have hinj:Function.Injective a:=fun i j e=>L.injective (congrArg (centered x o) e)
  have ho:o∉Set.range a:=by
    rintro ⟨i,e⟩
    exact L.ne_zero i (by simp [Function.comp_apply,e,centered])
  have C:=Fintype.card_le_of_injective (Fin.cons o a) (Fin.cons_injective_of_injective ho hinj)
  simpa using C

theorem su_isometry {g:ℝ}(gp:0<g)(x y:Positions N)(o:Fin N)
    (hx:∑a,point x a=0)(hy:∑a,point y a=0)
    (h:∀ a b,physicalMass g x a b=physicalMass g y a b):
    ∃ O:D3Transverse ≃ₗᵢ[ℝ] D3Transverse,∀ a,point y a=O (point x a):=by
  obtain ⟨O,H⟩:=labeled_mass_recovers_vacuum gp x y o h
  have J(a:Fin N):point y a=O (point x a)+(point y o-O (point x o)):=by
    rw [H a,map_sub];abel
  have S:∑a,point y a=∑a,(O (point x a)+(point y o-O (point x o))) :=
    sum_congr rfl (fun a _=>J a)
  rw [hy,sum_add_distrib,←map_sum,hx,map_zero,zero_add,sum_const,card_univ,Fintype.card_fin,
    ←Nat.cast_smul_eq_nsmul ℝ] at S
  have P:0<(N:ℝ):=by exact_mod_cast lt_of_le_of_lt (Nat.zero_le o.val) o.isLt
  have C:point y o-O (point x o)=0:=(smul_eq_zero.mp S.symm).resolve_left P.ne'
  exact ⟨O,fun a=>by rw [J a,C,add_zero]⟩

def sevenVacuum:Positions 7:=fun a j=>(if a=j.succ then 1 else 0)-1/7

theorem seven_traceless(j:Fin 6):∑a,sevenVacuum a j=0:=by
  unfold sevenVacuum
  rw [sum_sub_distrib]
  simp

theorem seven_centered (i:Fin 6):centered sevenVacuum 0 i.succ=EuclideanSpace.single i 1:=by
  ext j
  simp [centered,point,scalarCoordinates,sevenVacuum,PiLp.single_apply,PiLp.sub_apply,eq_comm]

theorem sharp_six_dimension {g:ℝ}(gp:0<g):
    (massGram g sevenVacuum 0).submatrix Fin.succ Fin.succ=1:=by
  rw [actual_gram_matrix gp,Matrix.submatrix_gram,Matrix.gram_eq_one_iff_orthonormal]
  have E:(centered sevenVacuum 0 ∘ Fin.succ)=fun i:Fin 6=>EuclideanSpace.single i (1:ℝ):=
    funext seven_centered
  rw [E]
  exact EuclideanSpace.orthonormal_single

theorem sharp_mass_minor {g:ℝ}(gp:0<g):
    ((massGram g sevenVacuum 0).submatrix Fin.succ Fin.succ).det=1:=by
  rw [sharp_six_dimension gp,Matrix.det_one]

#print axioms minimum_marked_brane_count
#print axioms su_isometry
#print axioms seven_traceless
#print axioms sharp_mass_minor
end AdS5CFT4.Moduli.DistanceGeometry
