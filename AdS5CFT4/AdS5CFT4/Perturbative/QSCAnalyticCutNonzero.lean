import AdS5CFT4.Perturbative.QSCAnalyticRootQ

/-! Nontriviality of each selected physical Q_i cut
for the infinite Laurent family, with the actual
analytic neighborhood of the unit circle replacing
the old polynomial-entire condition. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Filter Set
open AdS5CFT4.Perturbative.QSC.ShortCut
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped Topology

theorem analytic_raw_rootQ_upperBank(g:ℝ)(f:Fin 4  →  ℂ  →  ℂ)(q:ℂ  →  Mat4)(G:0<g)
    (t:ℝ)(H:|t|<2*g):analyticRootQRaw g f q (upperRoot g t)=analyticCutQRaw g f q false t:=by
  unfold analyticRootQRaw analyticCutQRaw analyticBankP
  rw [upperRoot_map g t G H]
  rfl

theorem analytic_raw_rootQ_exterior(g:ℝ)(f:Fin 4  →  ℂ  →  ℂ)(q:ℂ  →  Mat4)(G:0<g)
    (u:ℂ)(U:0<u.im):analyticRootQRaw g f q (exterior g u)=analyticRawQ g f q u:=by
  unfold analyticRootQRaw analyticRawQ
  rw [(exterior_spec g u G (upper_slit g u U)).2]
  rfl

theorem analytic_raw_cutQ_zero_imaginary(g R:ℝ)(f:Fin 4  →  ℂ  →  ℂ)(q:ℂ  →  Mat4)
    (F:∀a w,‖w‖<R → AnalyticAt ℂ (f a) w)(R1:1<R)
    (D:∀u,0<u.im → MatrixDiffAt q u)(G:0<g)(i:Fin 4)
    (H:∀t:ℝ,|t|<2*g → analyticCutQRaw g f q false t i=0):
    ∀u:ℂ,0<u.im → u.re=0 → analyticRawQ g f q u i=0:=by
  have A:AnalyticOnNhd ℂ (fun x => analyticRootQRaw g f q x i) exteriorRay:=
    fun x X => analytic_raw_rootQ_analytic g R f q F D x (analytic_exteriorRay_domain g R G R1 X) i
  have J:∀t:ℝ,|t|<2*g → analyticRootQRaw g f q (upperRoot g t) i=0:=by
    intro t T
    rw [analytic_raw_rootQ_upperBank g f q G t T]
    exact H t T
  have B:=A.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const exteriorRay_connected I_mem_exteriorRay
    (root_arc_frequent g G _ J)
  intro u U R0
  have V:=B (actual_imaginary_exterior_ray g G u U R0)
  rw [show (fun x => analyticRootQRaw g f q x i) (exterior g u)=analyticRawQ g f q u i from
    congrFun (analytic_raw_rootQ_exterior g f q G u U) i] at V
  exact V

theorem analytic_trialQ_physical_definition {g d:ℝ}{f:Fin 4  →  ℂ  →  ℂ}(T:AnalyticPhysicalTrial g d f):
    analyticPhysicalQ T=physicalQ T.data.R T.mixed.Q:=by
  funext u
  have H:=congrFun T.actualR u
  change downQ (chiAction (laurentP g f u)) (T.mixed.Q (u+I/2))=
    downQ (T.data.R u) (T.mixed.Q (u+I/2))
  rw [H]

theorem analytic_trialQ_leading {g d:ℝ}{f:Fin 4  →  ℂ  →  ℂ}(T:AnalyticPhysicalTrial g d f)
    (D:4<d)(E:d<5)(z:ℂ)(Z:1<z.im)(A:Above T.data.asymHeight z)
    (B:Above T.mixed.asymHeight (z+I/2))(i:Fin 4):
    Tendsto (fun n:ℕ => analyticPhysicalQ T (rising z n) i/(rising z n)^(kinH d i-1)) atTop (𝓝 (-1)):=by
  rw [analytic_trialQ_physical_definition T]
  exact projectedQ_leading d D E T.data.R T.data.reducedR T.mixed.Q (T.data.reducedP 0)
    T.data.evenR.2 T.data.leadingProducts z Z (fun n => T.data.asymR _ (above_rising _ _ A n))
    (T.mixed.commonLeading _ B) i

theorem analytic_trial_cut_nonzero {g d:ℝ}{f:Fin 4  →  ℂ  →  ℂ}(T:AnalyticPhysicalTrial g d f)
    (G:0<g)(D:4<d)(E:d<5)(R:ℝ)(R1:1<R)(F:∀a w,‖w‖<R → AnalyticAt ℂ (f a) w)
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
  have L:=analytic_trialQ_leading T D E z (by rw [Z];exact H1) (by unfold Above;rw [Z];exact H2) W i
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

#print axioms analytic_raw_cutQ_zero_imaginary
#print axioms analytic_trial_cut_nonzero
end AdS5CFT4.Perturbative.QSC.MixedQ
