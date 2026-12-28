import AdS5CFT4.Perturbative.QSCParamPolyResidual

/-! For fixed actual nonresonant exponents and fixed
leading amplitudes, every genuine even QQ seed can
be constructed with polynomial response in a complex
Laurent parameter. The recursively determined next
coefficient is not a freely chosen interpolation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Polynomial

structure PolySeedFamily(p r:ℂ→ℂ→Vec4)(m:Vec4)(h:ℂ)(v:Vec4)(k:ℕ) where
  seed:∀u,ColumnSeed (p u) (r u) m h v k
  poly:∀a,ParamPolynomial (fun u w=>(seed u).B w a)
  joint:∀a,Continuous (fun q:ℂ × ℂ=>(seed q.1).B q.2 a)
  entire:∀u a,Differentiable ℂ (fun w=>(seed u).B w a)

theorem polySeed_family_first(p r:ℂ→ℂ→Vec4)(m:Vec4)(h:ℂ)(v:Vec4)
    (P:∀u,EvenAnalytic (p u))(R:∀u,EvenAnalytic (r u))
    (V:∀u,coeffOperator m (p u 0) (r u 0) h*ᵥv=0):
    Nonempty (PolySeedFamily p r m h v 1):=by
  classical
  choose S HS using fun u=>seed_first_exact (p u) (r u) m h v (P u) (R u) (V u)
  have B(u:ℂ)(w:ℂ)(a:Fin 4):(S u).B w a=v a:=by rw [HS u]
  refine ⟨⟨S,?_,?_,?_⟩⟩
  · intro a
    simpa only [B] using paramPoly_const (fun _=>v a)
  · intro a
    simp_rw [B]
    exact continuous_const
  · intro u a
    simp_rw [B]
    exact differentiable_const _

theorem polySeed_family_next(p r:ℂ→ℂ→Vec4)(m A R0:Vec4)(h:ℂ)(v:Vec4)
    (P:∀u,EvenAnalytic (p u))(R:∀u,EvenAnalytic (r u))
    (PP:∀a,ParamPolynomial (fun u w=>p u w a))
    (RR:∀a,ParamPolynomial (fun u w=>r u w a))
    (P0:∀u,p u 0=A)(R1:∀u,r u 0=R0)
    (k:ℕ)(K:0<k)(N:det (coeffOperator m A R0 (h-2*(k:ℂ)))≠0)
    (S:PolySeedFamily p r m h v k):
    Nonempty (PolySeedFamily p r m h v (k+1)):=by
  classical
  let L:=coeffOperator m A R0 (h-2*(k:ℂ))
  have L0:det L≠0:=N
  let B:ℂ→ℂ→Vec4:=fun u=>(S.seed u).B
  let G:ℂ→ℂ→Vec4:=fun u=>(S.seed u).rem
  have Q(a:Fin 4):∃T:Polynomial ℂ,∀u,G u 0 a=T.eval u:=
    paramPoly_divided_center
      (fun u w=>actualResidual (p u) (r u) m h (B u) w a)
      (fun u w=>G u w a) (2*k+1)
      (paramPoly_actualResidual p r B m h PP RR S.poly a)
      (fun u w=>(S.seed u).factor w a)
      (fun u=>((S.seed u).regular.2 a).continuousAt)
  choose T T0 using Q
  let c:ℂ→Vec4:=fun u=>L⁻¹*ᵥ(-I • G u 0)
  let Cpoly(a:Fin 4):Polynomial ℂ:=∑b:Fin 4,C (L⁻¹ a b*(-I))*T b
  have CT(u:ℂ)(a:Fin 4):c u a=(Cpoly a).eval u:=by
    unfold c Cpoly
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, eval_finsetSum, eval_mul, eval_C, T0]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have V(u:ℂ):coeffOperator m (p u 0) (r u 0) (h-2*(k:ℂ))*ᵥc u= -I • (S.seed u).rem 0:=by
    rw [P0,R1]
    change L*ᵥc u= -I • G u 0
    unfold c
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr L0),one_mulVec]
  choose U HU using fun u=>seed_next_exact (p u) (r u) m h v (P u) (R u) k K (S.seed u) (c u) (V u)
  have X(u:ℂ)(w:ℂ)(a:Fin 4):(U u).B w a=B u w a+w^(2*k)*(Cpoly a).eval u:=by
    rw [HU u]
    change B u w a+w^(2*k)*c u a=_
    rw [CT] 
  refine ⟨⟨U,?_,?_,?_⟩⟩
  · intro a
    simp_rw [X]
    exact paramPoly_add (S.poly a) (paramPoly_mul (paramPoly_const (fun w=>w^(2*k))) (paramPoly_unary (Cpoly a)))
  · intro a
    simp_rw [X]
    exact (S.joint a).add ((continuous_snd.pow _).mul ((Cpoly a).continuous.comp continuous_fst))
  · intro u a
    simp_rw [X]
    exact (S.entire u a).add ((differentiable_id.pow _).mul (differentiable_const _))

theorem polySeed_family_exists(p r:ℂ→ℂ→Vec4)(m A R0:Vec4)(h:ℂ)(v:Vec4)
    (P:∀u,EvenAnalytic (p u))(R:∀u,EvenAnalytic (r u))
    (PP:∀a,ParamPolynomial (fun u w=>p u w a))
    (RR:∀a,ParamPolynomial (fun u w=>r u w a))
    (P0:∀u,p u 0=A)(R1:∀u,r u 0=R0)
    (V:coeffOperator m A R0 h*ᵥv=0)
    (N:∀k:ℕ,0<k→det (coeffOperator m A R0 (h-2*(k:ℂ)))≠0)
    (n:ℕ):Nonempty (PolySeedFamily p r m h v (n+1)):=by
  induction n with
  | zero =>
      apply polySeed_family_first p r m h v P R
      intro u
      rw [P0,R1,V]
  | succ n ih =>
      obtain ⟨S⟩:=ih
      exact polySeed_family_next p r m A R0 h v P R PP RR P0 R1 (n+1) (by omega) (N _ (by omega)) S

#print axioms polySeed_family_exists
end AdS5CFT4.Perturbative.QSC.MixedQ
