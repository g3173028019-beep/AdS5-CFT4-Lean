import AdS5CFT4.Perturbative.QSCAdaptiveUnique
import AdS5CFT4.Perturbative.QSCAnalyticSameBank
import AdS5CFT4.Perturbative.QSCKonishiTrialQAsymptotic

/-! Read actual Q_i from the adaptive noninteger
physical data. The leading contraction remains −1,
so no selected physical short-cut row vanishes
identically. The existing exact one-bank continuation
then applies throughout the noninteger dimension
domain, without a weak window assumption. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter BigOperators Set
open AdS5CFT4.Perturbative.QSC.ShortCut
open scoped Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

theorem laurent_adaptive_physical (g d:ℝ)(G:0<g)(D:4<d)(J:NonintegerDim d)
    (f:Fin 4→ℂ→ℂ)(F:LaurentAnalytic f)
    (A:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA d a):
    Nonempty (AnalyticPhysicalTrial g d f):=by
  obtain ⟨X,P,R⟩:=actual_laurent_data g d G f F A
  obtain ⟨S⟩:=konishi_mixed_noninteger d D J X
  exact ⟨⟨X,P,R,S⟩⟩

theorem projectedQ_leading_all(d:ℝ)(D:4<d)(R r:ℂ→Vec4)(q:ℂ→Mat4)(p0:Vec4)
    (B0:∀a,AnalyticAt ℂ (fun w=>r w a) 0)(P:∀a,p0 a*r 0 a=kinProducts d a)
    (z:ℂ)(Z:1<z.im)(A:∀n,R (rising z n)=physicalRChart r (rising z n))
    (B:Tendsto (fun n:ℕ=>powerNormalized kinM (kinH d) (q (rising (z+I/2) n)) (rising (z+I/2) n))
      atTop (𝓝 (kinLeading p0 d)))(i:Fin 4):
    Tendsto (fun n:ℕ=>physicalQ R q (rising z n) i/(rising z n)^(kinH d i-1))
      atTop (𝓝 (-1)):=by
  have W:=vertical_inverse_tendsto z 1 (show High 1 z from ⟨Z,by simpa using Z⟩)
  have J(a:Fin 4):Tendsto (fun n:ℕ=>powerNormalized kinM (kinH d)
      (q (rising z n+I/2)) (rising z n+I/2) a i) atTop (𝓝 (kinLeading p0 d a i)):=by
    have C:Continuous (fun M:Mat4=>M a i):=by fun_prop
    simpa only [Function.comp_def,rising_half] using C.continuousAt.tendsto.comp B
  have R0(a:Fin 4):Tendsto (fun n:ℕ=>r (rising z n)⁻¹ a) atTop
      (𝓝 (r 0 a)):= (B0 a).continuousAt.tendsto.comp W
  have M(a:Fin 4):Tendsto (fun n:ℕ=>(1+(I/2)*(rising z n)⁻¹)^(kinH d i-kinM a)) atTop (𝓝 1):=by
    have C:ContinuousAt (fun w:ℂ=>(1+(I/2)*w)^(kinH d i-kinM a)) 0:=
      (shifted_power_hasDeriv _ _).continuousAt
    simpa [Function.comp_def] using C.tendsto.comp W
  have V(a:Fin 4):Tendsto (fun n:ℕ=>r (rising z n)⁻¹ a*((1+(I/2)*(rising z n)⁻¹)^(kinH d i-kinM a))*
        powerNormalized kinM (kinH d) (q (rising z n+I/2)) (rising z n+I/2) a i)
      atTop (𝓝 (r 0 a*kinLeading p0 d a i)):=by
    simpa only [mul_one] using ((R0 a).mul (M a)).mul (J a)
  let L:=fun n:ℕ=> -(∑a:Fin 4,r (rising z n)⁻¹ a*((1+(I/2)*(rising z n)⁻¹)^(kinH d i-kinM a))*
        powerNormalized kinM (kinH d) (q (rising z n+I/2)) (rising z n+I/2) a i)
  have H:Tendsto L atTop (𝓝 (-(∑a:Fin 4,r 0 a*kinLeading p0 d a i))):=by
    unfold L
    simp only [Fin.sum_univ_four]
    exact ((((V 0).add (V 1)).add (V 2)).add (V 3)).neg
  rw [kin_leading_pair_all _ _ d D P i] at H
  apply H.congr
  intro n
  have U:0<(rising z n).im:=by
    rw [rising_im]
    have V:0≤(n:ℝ):=by positivity
    linarith
  exact (projectedQ_normalized d R r q _ U (A n) i).symm

theorem analytic_trialQ_leading_all {g d:ℝ}{f:Fin 4  →  ℂ  →  ℂ}(T:AnalyticPhysicalTrial g d f)
    (D:4<d)(z:ℂ)(Z:1<z.im)(A:Above T.data.asymHeight z)
    (B:Above T.mixed.asymHeight (z+I/2))(i:Fin 4):
    Tendsto (fun n:ℕ => analyticPhysicalQ T (rising z n) i/(rising z n)^(kinH d i-1)) atTop (𝓝 (-1)):=by
  rw [analytic_trialQ_physical_definition T]
  exact projectedQ_leading_all d D T.data.R T.data.reducedR T.mixed.Q (T.data.reducedP 0)
    T.data.evenR.2 T.data.leadingProducts z Z (fun n => T.data.asymR _ (above_rising _ _ A n))
    (T.mixed.commonLeading _ B) i

theorem analytic_trial_cut_nonzero_all {g d:ℝ}{f:Fin 4  →  ℂ  →  ℂ}(T:AnalyticPhysicalTrial g d f)
    (G:0<g)(D:4<d)(R:ℝ)(R1:1<R)(F:∀a w,‖w‖<R → AnalyticAt ℂ (f a) w)
    (i:Fin 4):∃t:ℝ,|t|<2*g ∧ analyticTrialCutQ T false t i≠0:=by
  by_contra! H
  have A:=analytic_raw_cutQ_zero_imaginary g R f T.mixed.Q F R1 T.mixed.upperHolomorphic G i H
  let h:=max 1 (max T.data.asymHeight T.mixed.asymHeight)+1
  let z:ℂ:=(h:ℂ)*I
  have H1:1<h:=by unfold h;linarith [le_max_left 1 (max T.data.asymHeight T.mixed.asymHeight)]
  have J2:T.data.asymHeight≤max T.data.asymHeight T.mixed.asymHeight:=le_max_left _ _
  have J3:T.mixed.asymHeight≤max T.data.asymHeight T.mixed.asymHeight:=le_max_right _ _
  have J4:max T.data.asymHeight T.mixed.asymHeight≤max 1 (max T.data.asymHeight T.mixed.asymHeight):=le_max_right _ _
  have H2:T.data.asymHeight<h:=by unfold h;linarith
  have H3:T.mixed.asymHeight<h:=by unfold h;linarith
  have Z:z.im=h:=by unfold z;simp [Complex.mul_im]
  have R0:z.re=0:=by unfold z;simp [Complex.mul_re]
  have W:Above T.mixed.asymHeight (z+I/2):=by unfold Above;norm_num [Complex.add_im,Z];linarith
  have L:=analytic_trialQ_leading_all T D z (by rw [Z];exact H1) (by unfold Above;rw [Z];exact H2) W i
  have C:∀n:ℕ,analyticPhysicalQ T (rising z n) i=0:=by
    intro n
    apply A
    · rw [rising_im,Z]
      have N:0≤(n:ℝ):=by positivity
      linarith
    · simp [rising,Complex.add_re,Complex.mul_re,R0]
  have L0:Tendsto (fun _:ℕ => (0:ℂ)) atTop (𝓝 (-1)):=by
    apply L.congr
    intro n
    rw [C n,zero_div]
  exact (by norm_num : (0:ℂ)≠ -1) (tendsto_nhds_unique tendsto_const_nhds L0)

#print axioms laurent_adaptive_physical
#print axioms analytic_trial_cut_nonzero_all
end AdS5CFT4.Perturbative.QSC.MixedQ
