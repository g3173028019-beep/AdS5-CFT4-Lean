import AdS5CFT4.Perturbative.QSCZhukoHolderGeometry

/-! The original two cut Q projections form a genuinely analytic
matrix wedge on the compact unit root circle (both branch endpoints
included). Pulling it back through the original square-root chart
therefore supplies the global half-Hölder modulus used by the
nonlinear measured Pfaffian reduction, with no additional L1 input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix MeasureTheory Set Filter Metric
open AdS5CFT4.Perturbative.QSC.ShortCut
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped Matrix.Norms.Elementwise Topology NNReal
set_option backward.isDefEq.respectTransparency false

theorem unitCircle_inv(x:ℂ)(X:x∈unitRootCircle):x⁻¹∈unitRootCircle:=by
  simp [unitRootCircle,mem_sphere_iff_norm,norm_inv,unitCircle_norm x X]

theorem upperRoot_inv_closed_map(g t:ℝ)(G:0<g)(T:|t|≤2*g):
    rapidity g (upperRoot g t)⁻¹=(t:ℂ):=by
  rw [←upperRoot_closed_map g t G T]
  unfold rapidity
  rw [inv_inv,add_comm]

theorem analytic_rootQ_closed_bank(g:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(q:ℂ→Mat4)
    (t:ℝ)(T:|t|≤2*g)(b:Bool):
    analyticRootQRaw g f q (if b then (upperRoot g t)⁻¹ else upperRoot g t)=
      analyticCutQRaw g f q b t:=by
  cases b
  · unfold analyticRootQRaw analyticCutQRaw analyticBankP
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [upperRoot_closed_map g t G T]
  · unfold analyticRootQRaw analyticCutQRaw analyticBankP
    simp only [↓reduceIte]
    rw [upperRoot_inv_closed_map g t G T]

def analyticWedgeRoot(g:ℝ)(f:Fin 4→ℂ→ℂ)(q:ℂ→Mat4)(x:ℂ):Mat4:=
  -(Qwedge (analyticRootQRaw g f q x) (analyticRootQRaw g f q x⁻¹))

theorem analytic_inverse_rootQ(g R:ℝ)(G:0<g)(R1:1<R)(f:Fin 4→ℂ→ℂ)(q:ℂ→Mat4)
    (F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(D:∀u,0<u.im→MatrixDiffAt q u)
    (x:ℂ)(X:x∈unitRootCircle)(i:Fin 4):
    AnalyticAt ℂ (fun y=>analyticRootQRaw g f q y⁻¹ i) x:=by
  have A:=analytic_raw_rootQ_analytic g R f q F D _ (unitCircle_domain g R G R1 (unitCircle_inv x X)) i
  exact A.comp (analyticAt_id.inv (unitCircle_ne x X))

theorem analytic_wedge_root(g R:ℝ)(G:0<g)(R1:1<R)(f:Fin 4→ℂ→ℂ)(q:ℂ→Mat4)
    (F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(D:∀u,0<u.im→MatrixDiffAt q u)
    (x:ℂ)(X:x∈unitRootCircle):
    AnalyticAt ℂ (analyticWedgeRoot g f q) x:=by
  have A(i:Fin 4):AnalyticAt ℂ (fun y=>analyticRootQRaw g f q y i) x:=
    analytic_raw_rootQ_analytic g R f q F D _ (unitCircle_domain g R G R1 X) i
  have B(i:Fin 4):AnalyticAt ℂ (fun y=>analyticRootQRaw g f q y⁻¹ i) x:=
    analytic_inverse_rootQ g R G R1 f q F D x X i
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  exact ((A i).mul (B j) |>.sub ((B i).mul (A j))).neg

theorem omega_exp_root_closed(g:ℝ)(G:0<g)(y:ℝ)(Y:y∈Omega.cutSegment g):
    |Real.log y/(2*Real.pi)|≤2*g:=by
  rw [←Omega.expReal_image g G] at Y
  obtain ⟨v,V,E⟩:=Y
  rw [←E,Omega.logExpReal]
  exact abs_le.mpr ⟨by linarith [V.1],V.2⟩

theorem omega_exp_wedge_root(g:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(q:ℂ→Mat4)
    (y:ℝ)(Y:y∈Omega.cutSegment g):
    omegaExpDensity (analyticCutQRaw g f q false) (analyticCutQRaw g f q true) y=
      analyticWedgeRoot g f q (upperRoot g (Real.log y/(2*Real.pi))):=by
  unfold omegaExpDensity analyticWedgeRoot
  rw [←analytic_rootQ_closed_bank g G f q _ (omega_exp_root_closed g G y Y) false,
      ←analytic_rootQ_closed_bank g G f q _ (omega_exp_root_closed g G y Y) true]
  rfl

theorem analytic_Qwedge_holder(g R:ℝ)(G:0<g)(R1:1<R)(f:Fin 4→ℂ→ℂ)(q:ℂ→Mat4)
    (F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(D:∀u,0<u.im→MatrixDiffAt q u):
    ∃M:ℝ,0≤M∧∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity (analyticCutQRaw g f q false) (analyticCutQRaw g f q true) y-
        omegaExpDensity (analyticCutQRaw g f q false) (analyticCutQRaw g f q true) x‖≤
          M*Real.sqrt |y-x|:=by
  obtain ⟨K,L⟩:=compact_contDiff_lipschitz unitRootCircle (isCompact_sphere _ _)
    (analyticWedgeRoot g f q) (analytic_wedge_root g R G R1 f q F D)
  obtain ⟨M,M0,H⟩:=omega_exp_root_holder g G
  refine ⟨K*M,by positivity,?_⟩
  intro x X y Y
  rw [omega_exp_wedge_root g G f q x X,omega_exp_wedge_root g G f q y Y]
  have rootMem (v : ℝ) (V : v ∈ Omega.cutSegment g) : upperRoot g (Real.log v/(2*Real.pi))∈unitRootCircle:=by
    simp [unitRootCircle,mem_sphere_iff_norm,upperRoot_closed_norm g _ G (omega_exp_root_closed g G v V)]
  have E:=L.dist_le_mul _ (rootMem y Y) _ (rootMem x X)
  simp only [dist_eq_norm] at E
  exact E.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (H x X y Y) K.coe_nonneg)

#print axioms analytic_Qwedge_holder
end AdS5CFT4.Perturbative.QSC.MixedQ
