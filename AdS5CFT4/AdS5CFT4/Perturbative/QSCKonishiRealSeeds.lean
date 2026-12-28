import AdS5CFT4.Perturbative.QSCRealSeedStep
import AdS5CFT4.Perturbative.QSCKonishiPhysicalSeeds

/-! Construct actual even seeds of every order obeying
the original real/imaginary P-row conjugation. The
reality of every coefficient is a consequence of the
real physical source and the actual nonresonant solve. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

theorem kin_lead_reality(s A:Vec4)(d:ℝ)(X:∀a,conj (A a)=s a*A a)(i:Fin 4):
    Reality (-s) (fun _=> (kinLeading A d).col i):=by
  intro w a
  change conj (I*A a/(kinH d i-kinM a))=(-s) a*(I*A a/(kinH d i-kinM a))
  simp only [div_eq_mul_inv,map_mul,map_inv₀,map_sub,conj_I,X,kin_real_h,kin_real_m,Pi.neg_apply]
  ring

theorem realSeed_next {s:Vec4}{p r:ℂ→Vec4}{m:Vec4}{h:ℂ}{v:Vec4}{k:ℕ}
    (S:ColumnSeed p r m h v k)(K:0<k)(Sign:RowSigns s)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(PG:RealGerm s p)(RG:RealGerm (-s) r)
    (B:Reality (-s) S.B)(M:∀a,conj (m a)=m a)(H:conj h=h)
    (N:det (coeffOperator m (p 0) (r 0) (h-2*(k:ℂ)))≠0):
    ∃T:ColumnSeed p r m h v (k+1),Reality (-s) T.B:=by
  let L:=coeffOperator m (p 0) (r 0) (h-2*(k:ℂ))
  let c:=L⁻¹*ᵥ(-I • S.rem 0)
  have V:L*ᵥc= -I • S.rem 0:=by
    unfold c
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr N),one_mulVec]
  have X(a:Fin 4):conj (p 0 a)=s a*p 0 a:=realGerm_zero s p PG a (P.2 a).continuousAt
  have Y(a:Fin 4):conj (r 0 a)= -s a*r 0 a:=realGerm_zero (-s) r RG a (R.2 a).continuousAt
  have F:∀a,conj (S.rem 0 a)=s a*S.rem 0 a:=rem_reality_zero S Sign PG RG B M H
  have C:conj (h-2*(k:ℂ))=h-2*(k:ℂ):=by simp [H,conj_two_actual]
  have J:=real_solve_fixed s m (p 0) (r 0) (h-2*(k:ℂ)) c (S.rem 0) Sign X Y M C N V F
  obtain ⟨T,T0⟩:=seed_next_exact p r m h v P R k K S c V
  refine ⟨T,?_⟩
  rw [T0]
  intro w a
  change conj (S.B (conj w) a+(conj w)^(2*k)*c a)= -s a*(S.B w a+w^(2*k)*c a)
  rw [map_add,map_mul,map_pow,conj_conj,B w a,J a]
  simp only [Pi.neg_apply]
  ring

theorem kin_real_column_exists(s:Vec4)(p r:ℂ→Vec4)(d:ℝ)(D:4<d)(E:d<5)
    (Sign:RowSigns s)(P:EvenAnalytic p)(R:EvenAnalytic r)(PG:RealGerm s p)(RG:RealGerm (-s) r)
    (L:∀a,p 0 a*r 0 a=kinProducts d a)(i:Fin 4)(n:ℕ):
    ∃S:ColumnSeed p r kinM (kinH d i) ((kinLeading (p 0) d).col i) (n+1),Reality (-s) S.B:=by
  induction n with
  | zero =>
    obtain ⟨S,S0⟩:=seed_first_exact p r kinM (kinH d i) ((kinLeading (p 0) d).col i) P R
      (kin_col_homogeneous _ _ d D E L i)
    refine ⟨S,?_⟩
    rw [S0]
    exact kin_lead_reality s (p 0) d (fun a=>realGerm_zero s p PG a (P.2 a).continuousAt) i
  | succ n ih =>
    obtain ⟨S,SR⟩:=ih
    apply realSeed_next S (by omega) Sign P R PG RG SR kin_real_m (kin_real_h d i)
    exact coeffOperator_det _ _ _ _ _ (kin_leading_det _ _ d D E L) (kin_leading_matrix _ _ d D E L)
      _ (fun j=>kinH_even_nonresonant d D E (n+1) (by omega) i j)

theorem kin_real_matrix_exists(s:Vec4)(p r:ℂ→Vec4)(d:ℝ)(D:4<d)(E:d<5)
    (Sign:RowSigns s)(P:EvenAnalytic p)(R:EvenAnalytic r)(PG:RealGerm s p)(RG:RealGerm (-s) r)
    (L:∀a,p 0 a*r 0 a=kinProducts d a)(n:ℕ):
    ∃S:KinMatrixSeed p r d (n+1),∀i,Reality (-s) (S.colSeeds i).B:=by
  classical
  choose S H using (fun i=>kin_real_column_exists s p r d D E Sign P R PG RG L i n)
  exact ⟨⟨S⟩,H⟩

#print axioms realSeed_next
#print axioms kin_real_matrix_exists
end AdS5CFT4.Perturbative.QSC.MixedQ
