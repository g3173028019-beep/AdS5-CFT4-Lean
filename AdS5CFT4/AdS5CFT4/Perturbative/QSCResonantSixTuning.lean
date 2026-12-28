import AdS5CFT4.Perturbative.QSCResonantSixCharge

/-! At Δ=6 the true selected resonant step places a
nontrivial linear condition on the actual third
Laurent coefficient. The preceding genuine even
seed is kept fixed. Exactly one coefficient along
the chosen physical basis direction removes this
first selected obstruction; this is not a proof of
simultaneous other columns or global gluing. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
set_option backward.isDefEq.respectTransparency false

abbrev SixSeed(p r:ℂ→Vec4)(k:ℕ):Type:=ColumnSeed p r kinM (kinH 6 0) resonanceV k

def sixObstruction {p r:ℂ→Vec4}(S:SixSeed p r 3):ℂ:=
  (resonanceC⁻¹*ᵥ(-I • S.rem 0)) 2

theorem sixSeed_exists(p r:ℂ→Vec4)(P:EvenAnalytic p)(R:EvenAnalytic r)
    (A:p 0=resonanceA)(B:r 0=chiAction resonanceA):Nonempty (SixSeed p r 3):=by
  have L:∀a,p 0 a*r 0 a=kinProducts 6 a:=by rw [A,B];exact kinInputA_products 6
  have V:coeffOperator kinM (p 0) (r 0) (kinH 6 0)*ᵥresonanceV=0:=by
    rw [A,B]
    exact kin_col_homogeneous_all _ _ 6 (by norm_num) (kinInputA_products 6) 0
  have K:=kin_leading_matrix_all (p 0) (r 0) 6 (by norm_num) L
  have E:exponentMatrix kinM (p 0) (r 0)*resonanceC=resonanceC*diagonal (kinH 6):=by
    rw [A,B]
    exact kin_leading_matrix_all _ _ 6 (by norm_num) (kinInputA_products 6)
  have NR(n:ℕ)(N:0<n)(N1:n<3):
      ∀b,kinH 6 0-2*(n:ℂ)≠kinH 6 b:=resonance_six_previous n N N1
  obtain ⟨U⟩:=seed_first p r kinM (kinH 6 0) resonanceV P R V
  obtain ⟨W⟩:=seed_next p r kinM (kinH 6 0) resonanceV P R 1 (by decide) U
    (coeffOperator_solve _ _ _ _ _ resonance_C_det E _ (NR 1 (by decide) (by decide)))
  exact seed_next p r kinM (kinH 6 0) resonanceV P R 2 (by decide) W
    (coeffOperator_solve _ _ _ _ _ resonance_C_det E _ (NR 2 (by decide) (by decide)))

theorem sixSeed_compatible {p r:ℂ→Vec4}(S:SixSeed p r 3)(P:EvenAnalytic p)(R:EvenAnalytic r)
    (A:p 0=resonanceA)(B:r 0=chiAction resonanceA):
    Nonempty (SixSeed p r 4) ↔ sixObstruction S=0:=by
  have E:exponentMatrix kinM (p 0) (r 0)*resonanceC=resonanceC*diagonal (kinH 6):=by
    rw [A,B]
    exact kin_leading_matrix_all _ _ 6 (by norm_num) (kinInputA_products 6)
  have NR(n:ℕ)(N:0<n)(N1:n<3):det (coeffOperator kinM (p 0) (r 0) (kinH 6 0-2*(n:ℂ)))≠0:=
    coeffOperator_det _ _ _ _ _ resonance_C_det E _ (resonance_six_previous n N N1)
  unfold SixSeed sixObstruction
  rw [seed_next_iff_actual_solve (by decide:0<(3:ℕ)) S P R NR]
  norm_num [Nat.cast_ofNat]
  rw [show kinH 6 0-6=kinH 6 2 by norm_num [kinH]]
  exact coeffOperator_resonant_solvable _ _ _ _ _ resonance_C_det E (kinH_injective 6 (by norm_num)) 2 _

theorem six_direction_chi(t:ℂ):chiAction (t • resonanceW)⬝ᵥresonanceV=0:=by
  have H:chiAction (t • resonanceW)=t • chiAction resonanceW:=by
    funext a
    fin_cases a <;> simp [chiAction,Pi.smul_apply,smul_eq_mul] <;>ring
  rw [H,smul_dotProduct,resonance_W_chi_V,smul_zero]

theorem sixPerturb_rem {p r:ℂ→Vec4}(S:SixSeed p r 3)(P:EvenAnalytic p)(R:EvenAnalytic r)
    (A:p 0=resonanceA)(B:r 0=chiAction resonanceA)
    (t:ℂ)(dp dr:ℂ→Vec4)(DP:EvenAnalytic dp)(DR:EvenAnalytic dr)
    (D0:dp 0=t • resonanceW)(D1:dr 0=chiAction (t • resonanceW)):
    (S.sourcePerturb dp dr P R DP DR).rem 0=S.rem 0-t • resonanceW:=by
  funext a
  rw [ColumnSeed.sourcePerturb_center S (by decide) dp dr P R DP DR a,D0,D1,B,resonance_R_V,six_direction_chi,mul_one,mul_zero,sub_zero]
  rfl

theorem sixPerturb_obstruction {p r:ℂ→Vec4}(S:SixSeed p r 3)(P:EvenAnalytic p)(R:EvenAnalytic r)
    (A:p 0=resonanceA)(B:r 0=chiAction resonanceA)
    (t:ℂ)(dp dr:ℂ→Vec4)(DP:EvenAnalytic dp)(DR:EvenAnalytic dr)
    (D0:dp 0=t • resonanceW)(D1:dr 0=chiAction (t • resonanceW)):
    sixObstruction (S.sourcePerturb dp dr P R DP DR)=sixObstruction S+I*t:=by
  unfold sixObstruction
  rw [sixPerturb_rem S P R A B t dp dr DP DR D0 D1,smul_sub,mulVec_sub,mulVec_smul,mulVec_smul,mulVec_smul,
    Pi.sub_apply]
  simp only [Pi.smul_apply,resonance_C_inverse_W,smul_eq_mul,mul_one]
  ring

theorem sixPerturb_tuning {p r:ℂ→Vec4}(S:SixSeed p r 3)(P:EvenAnalytic p)(R:EvenAnalytic r)
    (A:p 0=resonanceA)(B:r 0=chiAction resonanceA)
    (t:ℂ)(dp dr:ℂ→Vec4)(DP:EvenAnalytic dp)(DR:EvenAnalytic dr)
    (D0:dp 0=t • resonanceW)(D1:dr 0=chiAction (t • resonanceW)):
    Nonempty (SixSeed (sourceShift p dp 3) (sourceShift r dr 3) 4) ↔ t=I*sixObstruction S:=by
  rw [sixSeed_compatible (S.sourcePerturb dp dr P R DP DR) (sourceShift_even p dp 3 P DP) (sourceShift_even r dr 3 R DR)
    (by rw [sourceShift_zero p dp 3 (by decide),A])
    (by rw [sourceShift_zero r dr 3 (by decide),B]),sixPerturb_obstruction S P R A B t dp dr DP DR D0 D1]
  constructor
  · intro H
    have Z:=congrArg (fun w:ℂ=>I*w) H
    change I*(sixObstruction S+I*t)=I*0 at Z
    rw [mul_add,←mul_assoc I I,←pow_two,I_sq,mul_zero,neg_one_mul] at Z
    exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using Z)).symm
  · intro J
    rw [J,←mul_assoc,←pow_two,I_sq,neg_one_mul,add_neg_cancel]

#print axioms sixSeed_compatible
#print axioms sixPerturb_tuning
end AdS5CFT4.Perturbative.QSC.MixedQ
