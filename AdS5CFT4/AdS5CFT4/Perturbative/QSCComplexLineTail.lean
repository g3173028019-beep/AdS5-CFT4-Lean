import AdS5CFT4.Perturbative.QSCComplexLineCanonical
import AdS5CFT4.Perturbative.QSCFiniteCutErrorBound

/-! Quantitative actual finite-height error,
simultaneously for a compact complex source disk.
The original finite seed, prefix and vertical tail
bound remain explicit: no independent approximation
of the parameter response is hypothesized. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter Set Metric
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

private theorem line_chain_cont(T:LaurentLine)(z:ℂ)(m:ℕ):
    Continuous (fun u:ℂ=>zChain (T.P u) (T.R u) z m):=by
  apply continuous_matrix
  intro a j
  obtain ⟨P,E⟩:=paramPoly_eval_at (T.chainPoly z m a j) 0
  simp_rw [E]
  exact P.continuous

private theorem line_seed_cont {T:LaurentLine}(S:ComplexLineSeeds T 16)(w:ℂ)(W:w≠0):
    Continuous (fun u:ℂ=>(ComplexLineSeeds.at S u).full w):=by
  apply continuous_matrix
  intro a j
  obtain ⟨P,E⟩:=paramPoly_eval_at (ComplexLineSeeds.fullPoly S w W a j) 0
  simp_rw [E]
  exact P.continuous

theorem ComplexLineSeeds.diskTail {T:LaurentLine}(S:ComplexLineSeeds T 16)(z:ℂ)(Z:0<z.im)(b:ℝ):
    ∃(m:ℕ)(c C:ℝ),1<z.im+(m:ℝ) ∧ 0≤C ∧
      ∀n:ℕ,∀u∈closedBall (0:ℂ) b,
      ‖ComplexLineSeeds.finite S z (m+n) u-ComplexLineSeeds.limit S z u‖≤
        C*actualTailRate c (z.im+(m:ℝ)) n:=by
  let E:=closedBall (0:ℂ) b
  let A0:=T.family b
  obtain ⟨ρ,ρ0,ρ1,Safe⟩:=chart_safe_uniform A0.g A0.gCont A0.gPos
  let X:=A0.data ρ ρ0 ρ1 Safe
  let A:=A0.upperData ρ ρ0 ρ1 Safe
  let F:FamilyMatrixSeed X 16:=lineRestrict S b ρ ρ0 ρ1 Safe
  obtain ⟨B⟩:=family_seed_uniform_bounds F
  let H:=max A.height (max 1 B.radius⁻¹)
  obtain ⟨m,M⟩:=above_exists H z
  let w:=rising z m
  have W:Above H w:=M
  have WY:1<w.im:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt W
  have H0(x:E):High (B.allBounds x).radius w:=by
    rw [B.radiusEq]
    exact ⟨WY,((le_max_right _ _).trans (le_max_right _ _)).trans_lt W⟩
  have C0(v:ℂ)(V:Above H v)(x:E):T.P x v=physicalPChart (T.p x) v ∧
      T.R x v=physicalRChart (T.r x) v:=⟨A.chartP x v ((le_max_left _ _).trans_lt V),
        A.chartR x v ((le_max_left _ _).trans_lt V)⟩
  let P:E→Mat4:=fun x=>zChain (A.P x) (A.R x) z m
  let Q:E→Mat4:=fun x=>(F.at x).full w
  have C1:Continuous P:=(line_chain_cont T z m).comp continuous_subtypeVal
  have C2:Continuous Q:=(line_seed_cont S w (upper_nonzero w (by linarith))).comp continuous_subtypeVal
  obtain ⟨p,PB⟩:=isCompact_univ.exists_bound_of_continuousOn C1.continuousOn
  obtain ⟨q,QB⟩:=isCompact_univ.exists_bound_of_continuousOn C2.continuousOn
  let D:=max 0 p*max 0 q
  refine ⟨m,B.cap,D,?_,by positivity,?_⟩
  · rw [←rising_im];exact WY
  · intro n u U
    let x:E:=⟨u,U⟩
    let C:=B.allBounds x
    let B0:SeedBounds (ComplexLineSeeds.at S u):=C
    have J:∀v,Above H v→High B0.radius v:=by
      intro v V
      change High C.radius v
      rw [B.radiusEq]
      exact ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt V,
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt V⟩
    have L:ComplexLineSeeds.limit S w u=(ComplexLineSeeds.at S u).highQ w:=
      ComplexLineSeeds.limitHighCanonical S u B0 H
        ((le_max_left _ _).trans (le_max_right _ _)) J (fun v V=>C0 v V x) w W
    have K:=finite_actual_high_error (ComplexLineSeeds.at S u) B0 T.dLow T.dHigh
      (fun v=>chiAction_null _) w (J w W) n
    have K0:=T.highChain u w H W (fun v V=>C0 v V x) n
    have E1:ComplexLineSeeds.finite S z (m+n) u=P x*
        (zChain (T.P u) (T.R u) w n*(ComplexLineSeeds.at S u).full (rising w n)):=by
      unfold ComplexLineSeeds.finite P
      change zChain (T.P u) (T.R u) z (m+n)*(ComplexLineSeeds.at S u).full (rising z (m+n))=_
      rw [zChain_append,rising_add,Matrix.mul_assoc]
      rfl
    have E2:ComplexLineSeeds.limit S z u=P x*(ComplexLineSeeds.at S u).highQ w:=by
      rw [ComplexLineSeeds.limitAtAnyHeight S u z Z m,L]
      rfl
    have K1:‖P x‖*‖Q x‖≤D:=mul_le_mul
      ((PB x (mem_univ _)).trans (le_max_right _ _))
      ((QB x (mem_univ _)).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)
    rw [E1,E2,←mul_sub,K0]
    calc
      _≤‖P x‖*‖zChain (physicalPChart (T.p u)) (physicalRChart (T.r u)) w n*
          (ComplexLineSeeds.at S u).full (rising w n)-(ComplexLineSeeds.at S u).highQ w‖:=norm_mul_le _ _
      _≤‖P x‖*(‖Q x‖*actualTailRate B.cap w.im n):=by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have V:B0.cap=B.cap:=B.capEq x
        rw [V] at K
        exact K
      _=‖P x‖*‖Q x‖*actualTailRate B.cap w.im n:=by ring
      _≤D*actualTailRate B.cap w.im n:=by
        apply mul_le_mul_of_nonneg_right K1
        unfold actualTailRate
        exact div_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) (Even.pow_nonneg (by decide) _)
      _=_:=by rw [rising_im]

#print axioms ComplexLineSeeds.diskTail
end AdS5CFT4.Perturbative.QSC.MixedQ
