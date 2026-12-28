import AdS5CFT4.SUSY.HarmonicMeasuredGram
/-! The physical central-charge projection in the actual positive
Gram is orthogonal. Real diagonal phase is self-adjoint by the
true creator/annihilator phase covariance; its distinct
eigenvalues force orthogonality, without treating arbitrary
un-normalized word labels as an orthonormal basis. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open scoped Classical

def legScale (d:Bool×BI→ℂ) (e:Bool×Fin 4→ℂ) (x:Leg):ℂ :=
  match x.2 with | .a i=>d (x.1,.inl i) | .b i=>d (x.1,.inr i) | .c i=>e (x.1,i)

lemma phase_creator_eval (d:Bool×BI→ℂ) (e:Bool×Fin 4→ℂ) (x:Leg) (v:PairFock):
    phase d e (createOp x v)=legScale d e x • createOp x (phase d e v) := by
  obtain ⟨s,c⟩:=x
  cases c with
  | a i=>exact congrArg (fun L:PairOp=>L v) (phase_BC d e s (.inl i))
  | b i=>exact congrArg (fun L:PairOp=>L v) (phase_BC d e s (.inr i))
  | c i=>exact congrArg (fun L:PairOp=>L v) (phase_FC d e s i)

lemma phase_annihilator_eval (d:Bool×BI→ℂ) (e:Bool×Fin 4→ℂ) (x:Leg) (v:PairFock):
    annihilateOp x (phase d e v)=legScale d e x • phase d e (annihilateOp x v) := by
  obtain ⟨s,c⟩:=x
  cases c with
  | a i=>exact congrArg (fun L:PairOp=>L v) (phase_BA d e s (.inl i))
  | b i=>exact congrArg (fun L:PairOp=>L v) (phase_BA d e s (.inr i))
  | c i=>exact congrArg (fun L:PairOp=>L v) (phase_FA d e s i)

lemma phase_vac (d:Bool×BI→ℂ) (e:Bool×Fin 4→ℂ):phase d e vacuum=vacuum:=by simp [vacuum]

lemma vacuum_phase_gram (d:Bool×BI→ℂ) (e:Bool×Fin 4→ℂ) (v:PairFock):
    gram vacuum (phase d e v)=gram vacuum v := by
  have H:(gramRight vacuum).comp (phase d e)=gramRight vacuum:=by
    apply basis.ext
    intro o
    change gram vacuum (phase d e (basis o))=gram vacuum (basis o)
    rw [←actual_basis_word]
    cases basisWord o with
    | nil=>simp [wordVal,phase_vac]
    | cons x xs=>simp [wordVal,phase_creator_eval,gram_smul_right,gram_vacuum_create]
  exact LinearMap.congr_fun H v

theorem real_phase_Adj (d:Bool×BI→ℂ) (e:Bool×Fin 4→ℂ)
    (hd:∀i,star (d i)=d i) (he:∀i,star (e i)=e i):
    Adj (phase d e) (phase d e) := by
  have S (x:Leg):star (legScale d e x)=legScale d e x := by
    obtain ⟨s,c⟩:=x
    cases c <;> simp [legScale,hd,he]
  apply adjoint_from_words
  intro xs
  induction xs with
  | nil=>intro v;simp [wordVal,phase_vac,vacuum_phase_gram]
  | cons x xs IH=>
    intro v
    rw [wordVal,phase_creator_eval,gram_smul_left,S,creator_Adj,IH,←gram_smul_right,
      ←phase_annihilator_eval,creator_Adj]

theorem center_phase_Adj (s:Bool):Adj (centerPhase 2 s) (centerPhase 2 s) := by
  unfold centerPhase
  apply real_phase_Adj
  · rintro ⟨t,c⟩;cases c <;> cases s <;> cases t <;> norm_num [bPhase,siteFactor]
  · rintro ⟨t,c⟩;cases s <;> cases t <;> norm_num [fPhase,siteFactor]

lemma adjoint_basis (A B:PairOp)
    (H:∀u v:Occ,gram (A (basis u)) (basis v)=gram (basis u) (B (basis v))) : Adj A B := by
  have E (u:Occ):gramRight (A (basis u))=(gramRight (basis u)).comp B:=by
    apply basis.ext
    intro v
    exact H u v
  intro u v
  have J:(gramRight v).comp A=gramRight (B v):=by
    apply basis.ext
    intro o
    have K:=LinearMap.congr_fun (E o) v
    change gram (A (basis o)) v=gram (basis o) (B v) at K
    change gram v (A (basis o))=gram (B v) (basis o)
    simpa only [gram_hermitian] using congrArg star K
  have F:=LinearMap.congr_fun J u
  change gram v (A u)=gram (B v) u at F
  simpa only [gram_hermitian] using congrArg star F

theorem projected_Adj (s:Bool):Adj (physProject s) (physProject s) := by
  apply adjoint_basis
  intro u v
  have E:=center_phase_Adj s (basis u) (basis v)
  rw [actual_weight,actual_weight,gram_smul_left,gram_smul_right] at E
  have R:star ((2:ℂ)^weightExp s u)=(2:ℂ)^weightExp s u:=by simp
  rw [R] at E
  simp only [physProject,diag_basis,gram_smul_left,gram_smul_right]
  by_cases U:weightExp s u=2 <;> by_cases V:weightExp s v=2
  · simp [U,V]
  · have Z:gram (basis u) (basis v)=0 := by
      have J:(2:ℂ)^weightExp s u≠(2:ℂ)^weightExp s v := by
        intro F;rw [U,show (2:ℂ)^(2:ℤ)=4 by norm_num] at F
        exact V ((weight_eq_four_iff _).mp F.symm)
      exact (mul_eq_zero.mp (show ((2:ℂ)^weightExp s u-(2:ℂ)^weightExp s v)*gram (basis u) (basis v)=0 by rw [sub_mul,E,sub_self])).resolve_left (sub_ne_zero.mpr J)
    simp [U,V,Z]
  · have Z:gram (basis u) (basis v)=0 := by
      have J:(2:ℂ)^weightExp s u≠(2:ℂ)^weightExp s v := by
        intro F;rw [V,show (2:ℂ)^(2:ℤ)=4 by norm_num] at F
        exact U ((weight_eq_four_iff _).mp F)
      exact (mul_eq_zero.mp (show ((2:ℂ)^weightExp s u-(2:ℂ)^weightExp s v)*gram (basis u) (basis v)=0 by rw [sub_mul,E,sub_self])).resolve_left (sub_ne_zero.mpr J)
    simp [U,V,Z]
  · simp [U,V]

lemma projectors_commute:physProject false*physProject true=physProject true*physProject false:=by
  apply basis.ext
  intro o
  simp only [physProject,Module.End.mul_apply,diag_basis,map_smul,smul_smul,mul_comm]

theorem physical_Adj:Adj physical physical := by
  unfold physical
  have H:=Adj_mul (projected_Adj false) (projected_Adj true)
  rw [←projectors_commute] at H
  exact H

#print axioms real_phase_Adj
#print axioms projected_Adj
#print axioms physical_Adj
end AdS5CFT4.SUSY.HarmonicPair
