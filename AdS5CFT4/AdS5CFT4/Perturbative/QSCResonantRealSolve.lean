import AdS5CFT4.Perturbative.QSCIntegerPacketTune
import AdS5CFT4.Perturbative.QSCKonishiRealSeeds
import AdS5CFT4.Perturbative.QSCKonishiRealParameters

/-! The singular resonant correction can preserve the
actual physical real/imaginary-row conjugation.
A solution to the literal inhomogeneous equation is
averaged with its signed conjugate; no inverse at a
singular coefficient matrix is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
open scoped ComplexConjugate

theorem signedConj_fixed_rhs(s b:Vec4)(Sign:RowSigns s)(B:∀a,conj (b a)=s a*b a):
    signedConj s (-I • b)= -I • b:=by
  funext a
  unfold signedConj
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_neg,conj_I,neg_neg,B]
  calc
    _= -(s a*s a)*(I*b a):=by ring
    _=_:=by rw [(Sign a).2];ring

theorem real_solvable_correction(s m A R:Vec4)(z:ℂ)(b:Vec4)(Sign:RowSigns s)
    (X:∀a,conj (A a)=s a*A a)(Y:∀a,conj (R a)= -s a*R a)
    (M:∀a,conj (m a)=m a)(Z:conj z=z)
    (B:∀a,conj (b a)=s a*b a)
    (E:∃x:Vec4,coeffOperator m A R z*ᵥx= -I • b):
    ∃x:Vec4,coeffOperator m A R z*ᵥx= -I • b ∧ ∀a,conj (x a)= -s a*x a:=by
  obtain ⟨x,V⟩:=E
  have U:=coeff_signed_conj s m A R z x Sign X Y M Z
  rw [V,signedConj_fixed_rhs s b Sign B] at U
  let y:Vec4:=(1/2:ℂ) • (x+signedConj s x)
  refine ⟨y,?_,?_⟩
  · unfold y
    rw [mulVec_smul,mulVec_add,V,U]
    funext a
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  · intro a
    unfold y signedConj
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,map_mul,map_add,map_neg,conj_conj,(Sign a).1]
    have N:conj (1/2:ℂ)=1/2:=by simp [div_eq_mul_inv,conj_two_actual]
    rw [N]
    ring_nf
    rw [show s a^2=1 by rw [pow_two,(Sign a).2]]
    ring

theorem realSeed_next_solvable {s:Vec4}{p r:ℂ→Vec4}{m:Vec4}{h:ℂ}{v:Vec4}{k:ℕ}
    (S:ColumnSeed p r m h v k)(K:0<k)(Sign:RowSigns s)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(PG:RealGerm s p)(RG:RealGerm (-s) r)
    (B:Reality (-s) S.B)(M:∀a,conj (m a)=m a)(H:conj h=h)
    (V:∃c:Vec4,coeffOperator m (p 0) (r 0) (h-2*(k:ℂ))*ᵥc= -I • S.rem 0):
    ∃T:ColumnSeed p r m h v (k+1),Reality (-s) T.B:=by
  have X(a:Fin 4):conj (p 0 a)=s a*p 0 a:=realGerm_zero s p PG a (P.2 a).continuousAt
  have Y(a:Fin 4):conj (r 0 a)= -s a*r 0 a:=realGerm_zero (-s) r RG a (R.2 a).continuousAt
  have F:∀a,conj (S.rem 0 a)=s a*S.rem 0 a:=rem_reality_zero S Sign PG RG B M H
  have C:conj (h-2*(k:ℂ))=h-2*(k:ℂ):=by simp [H,conj_two_actual]
  obtain ⟨c,C0,J⟩:=real_solvable_correction s m (p 0) (r 0) (h-2*(k:ℂ)) (S.rem 0) Sign X Y M C F V
  obtain ⟨T,T0⟩:=seed_next_exact p r m h v P R k K S c C0
  refine ⟨T,?_⟩
  rw [T0]
  intro w a
  change conj (S.B (conj w) a+(conj w)^(2*k)*c a)= -s a*(S.B w a+w^(2*k)*c a)
  rw [map_add,map_mul,map_pow,conj_conj,B w a,J a]
  simp only [Pi.neg_apply]
  ring

#print axioms real_solvable_correction
#print axioms realSeed_next_solvable
end AdS5CFT4.Perturbative.QSC.MixedQ
