import AdS5CFT4.Perturbative.QSCChargePowerIndependence

/-! Analytic continuation of a literal linear combination of actual
cut projections to the original imaginary orbit, then separation
of distinct physical charge powers. In particular the entire set
of four Q_i cut values spans the full four-dimensional source space,
not merely four individually nonzero scalar functions. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter Set
open AdS5CFT4.Perturbative.QSC.ShortCut
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem analytic_cut_linear_zero(g R:ℝ)(G:0<g)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)
    (q:ℂ→Mat4)(D:∀u,0<u.im→MatrixDiffAt q u)(c:Vec4)
    (H:∀t∈Ioo (-2*g) (2*g),(∑i:Fin 4,c i*analyticCutQRaw g f q false t i)=0):
    ∀u:ℂ,0<u.im→u.re=0→(∑i:Fin 4,c i*analyticRawQ g f q u i)=0:=by
  let L:ℂ→ℂ:=fun x=>∑i:Fin 4,c i*analyticRootQRaw g f q x i
  have A:AnalyticOnNhd ℂ L exteriorRay:=by
    intro x X
    have K(i:Fin 4):AnalyticAt ℂ (fun y=>c i*analyticRootQRaw g f q y i) x:=
      analyticAt_const.mul (analytic_raw_rootQ_analytic g R f q F D x (analytic_exteriorRay_domain g R G R1 X) i)
    unfold L
    simp only [Fin.sum_univ_four]
    exact (((K 0).add (K 1)).add (K 2)).add (K 3)
  have J:∀t:ℝ,|t|<2*g→L (upperRoot g t)=0:=by
    intro t V
    unfold L
    rw [analytic_raw_rootQ_upperBank g f q G t V]
    exact H t ⟨by linarith [(abs_lt.mp V).1],(abs_lt.mp V).2⟩
  have B:=A.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const exteriorRay_connected I_mem_exteriorRay
    (root_arc_frequent g G L J)
  intro u U R0
  have E:=B (actual_imaginary_exterior_ray g G u U R0)
  unfold L at E
  rw [analytic_raw_rootQ_exterior g f q G u U] at E
  exact E

def CutIndependent(q:ℝ→Vec4)(a b:ℝ):Prop:=
  ∀c:Vec4,(∀t∈Ioo a b,(∑i:Fin 4,c i*q t i)=0)→c=0

theorem actual_trial_cut_independent(g d R:ℝ)(G:0<g)(D:4<d)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)
    (T:AnalyticPhysicalTrial g d f):
    CutIndependent (analyticTrialCutQ T false) (-2*g) (2*g):=by
  intro c C
  have H:=analytic_cut_linear_zero g R G R1 f F T.mixed.Q T.mixed.upperHolomorphic c C
  let h:=max 1 (max T.data.asymHeight T.mixed.asymHeight)+1
  let z:ℂ:=(h:ℂ)*I
  have H1:1<h:=by unfold h;linarith [le_max_left 1 (max T.data.asymHeight T.mixed.asymHeight)]
  have H2:T.data.asymHeight<h:=by
    unfold h
    linarith [(le_max_left T.data.asymHeight T.mixed.asymHeight).trans (le_max_right 1 _)]
  have H3:T.mixed.asymHeight<h:=by
    unfold h
    linarith [(le_max_right T.data.asymHeight T.mixed.asymHeight).trans (le_max_right 1 _)]
  have Z:z.im=h:=by unfold z;simp [Complex.mul_im]
  have R0:z.re=0:=by unfold z;simp [Complex.mul_re]
  have Z0:High 1 z:=by rw [High,Z];exact ⟨H1,by simpa using H1⟩
  have W:Above T.mixed.asymHeight (z+I/2):=by unfold Above;norm_num [Complex.add_im,Z];linarith
  let e:=fun i:Fin 4=>kinHReal d i-1
  have E:e 2<e 3∧e 3<e 0∧e 0<e 1:=by
    dsimp [e]
    constructor
    · norm_num [kinHReal] <;> linarith
    · constructor <;>norm_num [kinHReal] <;>linarith
  apply four_charge_independent (rising z)
    (fun n=>high_nonzero _ _ (high_rising _ _ Z0 n)) (vertical_inverse_tendsto z 1 Z0)
    (fun n=>analyticPhysicalQ T (rising z n)) e c E
  · intro i
    have L:=analytic_trialQ_leading_all T D z (by rw [Z];exact H1)
      (by unfold Above;rw [Z];exact H2) W i
    simpa only [e,Complex.ofReal_sub,kinH_ofReal,Complex.ofReal_one] using L
  · intro n
    exact H (rising z n) (by rw [rising_im,Z];positivity)
      (by simp [rising,Complex.add_re,Complex.mul_re,R0])

theorem paired_downQ_entry(r:Vec4)(M:Mat4)(p0:Vec4)(d:ℝ)(i:Fin 4):
    downQ r (pairedQ p0 d M) i=downQ r M i*pairColumnScale p0 d i:=by
  unfold downQ pairedQ
  simp [vecMul,dotProduct,mul_diagonal,Fin.sum_univ_four]
  ring

theorem normalized_column_scale_nonzero(g d:ℝ)(D:4<d)(f:Fin 4→ℂ→ℂ)
    (T:NormalizedPhysicalTrial g d f)(i:Fin 4):
    pairColumnScale (T.data.reducedP 0) d i≠0:=by
  have N:=mixed_noninteger_det_nonzero T.mixed.original D I (by simp)
  have P:=T.mixed.originalPair I (by simp)
  obtain ⟨A,B⟩:=physicalPair_two_ne _ _ _ N P
  fin_cases i <;>simp [pairColumnScale,A,B]

theorem normalized_trial_cut_independent(g d R:ℝ)(G:0<g)(D:4<d)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)
    (T:NormalizedPhysicalTrial g d f):
    CutIndependent (analyticCutQRaw g f T.mixed.Q false) (-2*g) (2*g):=by
  intro c C
  let T0:AnalyticPhysicalTrial g d f:=⟨T.data,T.actualP,T.actualR,T.mixed.original⟩
  have H:=actual_trial_cut_independent g d R G D R1 f F T0
  have A:∀t i,analyticCutQRaw g f T.mixed.Q false t i=
      analyticTrialCutQ T0 false t i*pairColumnScale (T.data.reducedP 0) d i:=by
    intro t i
    unfold analyticTrialCutQ analyticCutQRaw
    rw [T.mixed.actual]
    exact paired_downQ_entry _ _ _ _ _
  have E:∀t∈Ioo (-2*g) (2*g),
      (∑i:Fin 4,(c i*pairColumnScale (T.data.reducedP 0) d i)*analyticTrialCutQ T0 false t i)=0:=by
    intro t V
    have K:=C t V
    simp_rw [A] at K
    convert K using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have K:=H (fun i=>c i*pairColumnScale (T.data.reducedP 0) d i) E
  funext i
  have J:=congrFun K i
  exact (mul_eq_zero.mp J).resolve_right (normalized_column_scale_nonzero g d D _ T i)

#print axioms actual_trial_cut_independent
#print axioms normalized_trial_cut_independent
end AdS5CFT4.Perturbative.QSC.MixedQ
