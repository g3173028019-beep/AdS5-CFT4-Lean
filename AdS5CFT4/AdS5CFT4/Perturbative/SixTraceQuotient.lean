import AdS5CFT4.Perturbative.SixTraceFaithful

/-! # A non-real formal coefficient root is not a physical anomalous dimension

For rank two the two non-real cubic coefficient eigenvectors are trace-null
on every traceless matrix pair. At rank three the formal root 10 likewise
vanishes physically. At ≥4 colors the independently measured three-state
space is faithful, and the literal cubic characterizes it in both directions.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.SixMix
open Matrix
set_option linter.unusedSimpArgs false

theorem excluded2 (v:Fin 3 → ℂ) (x:ℂ) (h:x≠20) (E:G 2 *ᵥ v=x • v) :
    ∀ X Z:Mat (Fin 2) ℂ,Z.trace=0 → readAt X Z (state v)=0 := by
  have a:=congrFun E 0
  have b:=congrFun E 1
  have c:=congrFun E 2
  norm_num [G,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul] at a b c
  have k:(x-20)*(v 0-v 1+2*v 2)=0:=by linear_combination -a+b-2*c
  have z: v 0-v 1+2*v 2=0:=(mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr h)
  intro X Z hZ
  rw [rank2_state X Z hZ,z,zero_mul]

theorem excluded2_complex_roots :
    cubic (2:ℂ) (6+2*Complex.I)=0 ∧ cubic (2:ℂ) (6-2*Complex.I)=0 := by
  rw [cubic_at_2,cubic_at_2]
  constructor
  · apply mul_eq_zero.mpr
    right
    linear_combination 4*Complex.I_sq
  · apply mul_eq_zero.mpr
    right
    linear_combination 4*Complex.I_sq

theorem rank3_state (X Z:Mat (Fin 3) ℂ) (hZ:Z.trace=0) (v:Fin 3 → ℂ) :
    readAt X Z (state v)=(v 0+2*v 2)*readAt X Z U+v 1*readAt X Z V := by
  rw [eval_state X Z v,rank3_W X Z hZ]
  ring

theorem excluded3 (v:Fin 3 → ℂ) (E:G 3 *ᵥ v=(10:ℂ) • v) :
    ∀ X Z:Mat (Fin 3) ℂ,Z.trace=0 → readAt X Z (state v)=0 := by
  have a:=congrFun E 0
  have b:=congrFun E 1
  norm_num [G,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul] at a b
  have q:v 1=0:=by linear_combination -(3*a+b)/10
  have p:v 0+2*v 2=0:=by linear_combination a/2+3*q
  intro X Z h
  rw [rank3_state X Z h,p,q,zero_mul,zero_mul,add_zero]

variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem physical_iff_cubic (i j k l:ι) (ij:i≠j) (ik:i≠k) (il:i≠l) (jk:j≠k) (jl:j≠l) (kl:k≠l)
    (x:ℂ) :
    (∃ v:Fin 3 → ℂ,
      (∃ X Z:Mat ι ℂ,X.trace=0∧Z.trace=0∧readAt X Z (state v)≠0) ∧
      ∀ X Z:Mat ι ℂ,X.trace=0 → Z.trace=0 → readAt X Z (oneLoop (state v))=x*readAt X Z (state v))
      ↔ cubic (Fintype.card ι:ℂ) x=0 := by
  constructor
  · rintro ⟨v,⟨X,Z,X0,Z0,H⟩,E⟩
    have hv:v≠0:=by
      intro e
      rw [e,eval_state] at H
      simp at H
    have h:(G (Fintype.card ι:ℂ)*ᵥ v-x • v)=0 :=
      all_four_separated i j k l ij ik il jk jl kl _ (by
        intro X Z X0 Z0
        have R:=E X Z X0 Z0
        rw [loop_state (readAt X Z) (eval_kills X Z X0 Z0) (eval_constant X Z)] at R
        simp only [eval_state,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at R ⊢
        linear_combination R)
    exact (eigvec_iff _ x).1 ⟨v,hv,sub_eq_zero.mp h⟩
  · exact actual_nonzero_eigen i j k l ij ik il jk jl kl x

end AdS5CFT4.Perturbative.SixMix
#print axioms AdS5CFT4.Perturbative.SixMix.excluded2
#print axioms AdS5CFT4.Perturbative.SixMix.excluded3
#print axioms AdS5CFT4.Perturbative.SixMix.physical_iff_cubic
