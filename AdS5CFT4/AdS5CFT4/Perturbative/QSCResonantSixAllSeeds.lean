import AdS5CFT4.Perturbative.QSCResonantSixPairedProjection
import AdS5CFT4.Perturbative.QSCResonantSixPhysical
import AdS5CFT4.Perturbative.QSCComplexLineSeeds

/-! Both Δ=6 resonances can be passed simultaneously
with the single genuine third-coefficient source
tuning. The other columns and all later orders are
nonresonant. The actual adaptive full matrix seed is
therefore constructible on this selected resonant
source subfamily. Resonant free column mixtures are
not uniquely fixed by this construction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
set_option backward.isDefEq.respectTransparency false

theorem six_nonresonant_except(k:ℕ)(K:0<k)(K0:k≠3)(i j:Fin 4):kinH 6 i-2*(k:ℂ)≠kinH 6 j:=by
  intro H
  have J:=(actual_even_resonances 6 (by norm_num) k K i j).mp H
  rcases J with ⟨_,_,A⟩|⟨_,_,A⟩|⟨_,_,A⟩|⟨_,_,A⟩
  all_goals
    have Z:(k:ℤ)≠3:=by exact_mod_cast K0
    have E:(k:ℤ)=(k:ℤ):=rfl
    first
    | have B:(6:ℤ)=2*(k:ℤ):=by exact_mod_cast A
      omega
    | have B:(6:ℤ)=2*(k:ℤ)+1:=by exact_mod_cast A
      omega
    | have B:(6:ℤ)=2*(k:ℤ)-1:=by exact_mod_cast A
      omega

theorem six_other_nonresonant(i:Fin 4)(I0:i≠0)(I1:i≠1)(j:Fin 4):kinH 6 i-2*(3:ℂ)≠kinH 6 j:=by
  intro H
  have J:=(actual_even_resonances 6 (by norm_num) 3 (by decide) i j).mp H
  rcases J with ⟨A,_,_⟩|⟨A,_,_⟩|⟨A,_,_⟩|⟨A,_,_⟩ <;> contradiction

theorem six_first_three(p:ℂ→Vec4)(P:EvenAnalytic p)(A:p 0=resonanceA)(i:Fin 4):
    Nonempty (ColumnSeed p (fun w=>chiAction (p w)) kinM (kinH 6 i) (resonanceC.col i) 3):=by
  let r:=fun w=>chiAction (p w)
  have R:=chiAction_even_analytic p P
  have B:r 0=chiAction resonanceA:=by change chiAction (p 0)=_;rw [A]
  have V:coeffOperator kinM (p 0) (r 0) (kinH 6 i)*ᵥresonanceC.col i=0:=by
    rw [A,B]
    exact kin_col_homogeneous_all _ _ 6 (by norm_num) (kinInputA_products 6) i
  have E:exponentMatrix kinM (p 0) (r 0)*resonanceC=resonanceC*diagonal (kinH 6):=by
    rw [A,B]
    exact kin_leading_matrix_all _ _ 6 (by norm_num) (kinInputA_products 6)
  obtain ⟨U⟩:=seed_first p r kinM (kinH 6 i) (resonanceC.col i) P R V
  obtain ⟨W⟩:=seed_next p r kinM (kinH 6 i) (resonanceC.col i) P R 1 (by decide) U
    (coeffOperator_solve _ _ _ _ _ resonance_C_det E _ (six_nonresonant_except 1 (by decide) (by decide) i))
  exact seed_next p r kinM (kinH 6 i) (resonanceC.col i) P R 2 (by decide) W
    (coeffOperator_solve _ _ _ _ _ resonance_C_det E _ (six_nonresonant_except 2 (by decide) (by decide) i))

theorem six_all_four(p:ℂ→Vec4)(P:EvenAnalytic p)(A:p 0=resonanceA)
    (S:SixSeed p (fun w=>chiAction (p w)) 4):
    ∀i:Fin 4,Nonempty (ColumnSeed p (fun w=>chiAction (p w)) kinM (kinH 6 i) (resonanceC.col i) 4):=by
  let r:=fun w=>chiAction (p w)
  have R:=chiAction_even_analytic p P
  have B:r 0=chiAction resonanceA:=by change chiAction (p 0)=_;rw [A]
  have E:exponentMatrix kinM (p 0) (r 0)*resonanceC=resonanceC*diagonal (kinH 6):=by
    rw [A,B]
    exact kin_leading_matrix_all _ _ 6 (by norm_num) (kinInputA_products 6)
  let L:=S.lowerOrder 3 (by decide)
  have O:sixObstruction L=0:=(sixSeed_compatible L P R A B).mp ⟨S⟩
  intro i
  by_cases I0:i=0
  · subst i;exact ⟨S⟩
  by_cases J:i=1
  · subst i
    obtain ⟨T⟩:=six_first_three p P A 1
    have C:=six_paired_obstruction L T
    rw [O,mul_zero] at C
    have V:kinH 6 1-2*(3:ℂ)=kinH 6 3:=by norm_num [kinH]
    have Q:∃c:Vec4,coeffOperator kinM (p 0) (r 0) (kinH 6 1-2*(3:ℂ))*ᵥc= -I • T.rem 0:=by
      rw [V]
      exact (coeffOperator_resonant_solvable _ _ _ _ _ resonance_C_det E (kinH_injective 6 (by norm_num)) 3 _).mpr C
    obtain ⟨c,Q0⟩:=Q
    obtain ⟨U,_⟩:=seed_next_exact p r kinM (kinH 6 1) (resonanceC.col 1) P R 3 (by decide) T c Q0
    exact ⟨U⟩
  · obtain ⟨T⟩:=six_first_three p P A i
    exact seed_next p r kinM (kinH 6 i) (resonanceC.col i) P R 3 (by decide) T
      (coeffOperator_solve _ _ _ _ _ resonance_C_det E _ (six_other_nonresonant i I0 J))

theorem six_post_orders(p:ℂ→Vec4)(P:EvenAnalytic p)(A:p 0=resonanceA)
    (S:SixSeed p (fun w=>chiAction (p w)) 4)(i:Fin 4)(n:ℕ):
    Nonempty (ColumnSeed p (fun w=>chiAction (p w)) kinM (kinH 6 i) (resonanceC.col i) (4+n)):=by
  let r:=fun w=>chiAction (p w)
  have R:=chiAction_even_analytic p P
  have B:r 0=chiAction resonanceA:=by change chiAction (p 0)=_;rw [A]
  have E:exponentMatrix kinM (p 0) (r 0)*resonanceC=resonanceC*diagonal (kinH 6):=by
    rw [A,B]
    exact kin_leading_matrix_all _ _ 6 (by norm_num) (kinInputA_products 6)
  induction n with
  | zero =>exact six_all_four p P A S i
  | succ n ih =>
    obtain ⟨T⟩:=ih
    exact seed_next p r kinM (kinH 6 i) (resonanceC.col i) P R (4+n) (by omega) T
      (coeffOperator_solve _ _ _ _ _ resonance_C_det E _ (six_nonresonant_except (4+n) (by omega) (by omega) i))

theorem six_matrix_seed(p:ℂ→Vec4)(P:EvenAnalytic p)(A:p 0=resonanceA)
    (S:SixSeed p (fun w=>chiAction (p w)) 4)(n:ℕ):
    Nonempty (KinMatrixSeed p (fun w=>chiAction (p w)) 6 (4+n)):=by
  classical
  refine ⟨⟨fun i=>?_⟩⟩
  exact (Classical.choice (six_post_orders p P A S i n)).retarget (by rw [A];rfl)

#print axioms six_all_four
#print axioms six_matrix_seed
end AdS5CFT4.Perturbative.QSC.MixedQ
