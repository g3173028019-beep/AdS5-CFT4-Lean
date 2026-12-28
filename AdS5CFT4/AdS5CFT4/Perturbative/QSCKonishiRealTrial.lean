import AdS5CFT4.Perturbative.QSCKonishiMixedReflection

/-! Actual finite-integer-spin QSC with the original
Laurent P reality conditions, not a formal series.
For every such physical trial an actual holomorphic
canonical mixed Q is produced and its exact upper
reflection obtained from the actual ordered limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped ComplexConjugate Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

theorem real_konishi_mixed_exists(d:ℝ)(D:4<d)(E:d<5)(X:KonishiUpperData d)
    (s:Vec4)(Sign:RowSigns s)(PG:RealGerm s X.reducedP)(RG:RealGerm (-s) X.reducedR)
    (PR:UpperReflect s X.P)(RR:UpperReflect s X.R):
    ∃T:KonishiMixedSolution X,∀z,0<z.im→T.Q (upperFlip z)=matrixReflection s d (T.Q z):=by
  obtain ⟨S,RealB⟩:=kin_real_matrix_exists s X.reducedP X.reducedR d D E Sign X.evenP X.evenR PG RG X.leadingProducts 15
  obtain ⟨B⟩:=seed_bounds_exist S X.evenP X.evenR D E X.leadingProducts
  let H:=max X.asymHeight (max 1 B.radius⁻¹)
  have high(z:ℂ)(Z:Above H z):High B.radius z:=by
    have A:1≤H:=(le_max_left _ _).trans (le_max_right _ _)
    have C:B.radius⁻¹≤H:=(le_max_right _ _).trans (le_max_right _ _)
    exact ⟨A.trans_lt Z,C.trans_lt Z⟩
  have asym(z:ℂ)(Z:Above H z):Above X.asymHeight z:=(le_max_left _ _).trans_lt Z
  have above_half(z:ℂ)(Z:Above H z):Above H (z+I/2):=by
    unfold Above at *
    simp [Complex.add_im,Complex.div_im]
    linarith
  have F:∀z,Above H z→S.highQ z=zTransfer X.P X.R z*S.highQ (z+I):=by
    intro z Z
    rw [zTransfer,X.asymP _ (asym _ (above_half _ Z)),X.asymR _ (asym _ (above_half _ Z))]
    exact high_actual_transport S B D E X.reducedNull z (high _ Z)
  let Q:=extendUpper X.P X.R S.highQ H
  have holo:∀z,0<z.im→MatrixDiffAt Q z:=by
    intro z Z
    exact extend_upper_holomorphic X.P X.R S.highQ H X.analyticP X.analyticR F
      (fun w W=>high_actual_holomorphic S B D E X.reducedNull w (high _ W)) z Z
  have detQ:∀z,0<z.im→det (Q z)=det (kinLeading (X.reducedP 0) d):=
    extend_determinant X.P X.R S.highQ H _ X.nullUpper
      (fun w W=>high_actual_determinant S B D E X.reducedNull w (high _ W))
  refine ⟨⟨Q,holo,?_,detQ,H,?_⟩,?_⟩
  · intro u U0
    have A:=extend_actual_transport X.P X.R S.highQ H F (u-I/2)
    change Q (u-I/2)=zTransfer X.P X.R (u-I/2)*Q (u-I/2+I) at A
    unfold zTransfer at A
    rw [show u-I/2+I/2=u by ring,show u-I/2+I=u+I/2 by ring] at A
    exact A
  · intro z Z
    apply (high_actual_leading S B D E X.reducedNull z (high _ Z)).congr
    intro n
    rw [show Q (rising z n)=S.highQ (rising z n) from
      extend_agrees_high X.P X.R S.highQ H F _ (above_rising H z Z n)]
  · exact full_mixed_reflect X S B D E s Sign PR RR RealB H high asym F

theorem reflecting_laurent_exists(g d:ℝ)(G:0<g)(D:4<d)(E:d<5)(f:Fin 4→ℂ→ℂ)
    (F:LaurentAnalytic f)(A:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA d a)
    (s:Vec4)(Sign:PhysicalRealitySigns s)(R:LaurentReality s f):
    ∃X:KonishiUpperData d,X.P=laurentP g f ∧ X.R=(fun z=>chiAction (laurentP g f z)) ∧
      ∃T:KonishiMixedSolution X,∀z,0<z.im→T.Q (upperFlip z)=matrixReflection s d (T.Q z):=by
  let p:=reducedLaurentP g f
  let P:=laurentP g f
  have B:EvenAnalytic p:=reducedLaurentP_even_analytic g G f F
  have C:UpperDiff P:=laurentP_upper_diff g G f F
  have E0:p 0=kinInputA d:=by funext a;exact (reducedLaurentP_leading g f a).trans (A a)
  obtain ⟨H,J⟩:=laurentP_eventual_chart g G f
  have I0:∀a,p 0 a*chiAction (p 0) a=kinProducts d a:=by
    intro a
    rw [E0]
    exact kinInputA_products d a
  have I1:∀z,Above H z→chiAction (P z)=physicalRChart (fun w=>chiAction (p w)) z:=by
    intro z Z
    rw [show P z=physicalPChart p z from J z Z]
    exact chiAction_physical_chart p z
  let X:KonishiUpperData d:=⟨p,fun w=>chiAction (p w),B,chiAction_even_analytic _ B,fun _=>chiAction_null _,I0,
    P,fun w=>chiAction (P w),C,chiAction_upper_diff _ C,fun _ _=>chiAction_null _,H,J,I1⟩
  have PG:RealGerm s p:=reduced_laurent_reality_germ s f R g
  have RG:=chi_reality_germ s Sign p PG
  obtain ⟨PR,RR⟩:=actual_laurent_upper_reflect s f R Sign g G
  exact ⟨X,rfl,rfl,real_konishi_mixed_exists d D E X s Sign.1 PG RG PR RR⟩

theorem reflecting_polynomial_trial_exists(g d:ℝ)(G:0<g)(D:4<d)(E:d<5)(c:Fin 4→Polynomial ℂ)
    (s:Vec4)(Sign:PhysicalRealitySigns s)(R:LaurentReality s (trialLaurent g d c)):
    ∃T:PhysicalTrial g d c,∀z,0<z.im→T.mixed.Q (upperFlip z)=matrixReflection s d (T.mixed.Q z):=by
  obtain ⟨X,P,R0,T,H⟩:=reflecting_laurent_exists g d G D E (trialLaurent g d c)
    (fun a w _=>trialLaurent_analytic g d c a w) (trialLaurent_leading g d G c) s Sign R
  exact ⟨⟨X,P,R0,T⟩,H⟩

#print axioms real_konishi_mixed_exists
#print axioms reflecting_polynomial_trial_exists
end AdS5CFT4.Perturbative.QSC.MixedQ
