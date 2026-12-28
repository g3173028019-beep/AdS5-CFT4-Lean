import AdS5CFT4.Perturbative.QSCAnalyticParameterUpper
import AdS5CFT4.Perturbative.QSCKonishiRootRay
import AdS5CFT4.Perturbative.QSCKonishiTrialQAsymptotic

/-! Genuine Q projection from an infinite analytic
Laurent source. The analytic domain is reduced to the
actual f-disk, not presumed entire. Since its radius
is >1, the physical unit cut and exterior imaginary
ray remain within the domain of the identity theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Metric Filter
open AdS5CFT4.Perturbative.QSC.ShortCut
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped Topology

def analyticRawQ(g:ℝ)(f:Fin 4  →  ℂ  →  ℂ)(q:ℂ  →  Mat4)(u:ℂ):Vec4:=
  downQ (chiAction (laurentP g f u)) (q (u+I/2))
def analyticBankP(g:ℝ)(f:Fin 4  →  ℂ  →  ℂ)(b:Bool)(t:ℝ):Vec4:=
  laurentAtRoot f (if b then (upperRoot g t)⁻¹ else upperRoot g t)
def analyticCutQRaw(g:ℝ)(f:Fin 4  →  ℂ  →  ℂ)(q:ℂ  →  Mat4)(b:Bool)(t:ℝ):Vec4:=
  downQ (chiAction (analyticBankP g f b t)) (q ((t:ℂ)+I/2))
def analyticRootQRaw(g:ℝ)(f:Fin 4  →  ℂ  →  ℂ)(q:ℂ  →  Mat4)(x:ℂ):Vec4:=
  downQ (chiAction (laurentAtRoot f x)) (q (rapidity g x+I/2))

def analyticPhysicalQ {g d:ℝ}{f:Fin 4  →  ℂ  →  ℂ}(T:AnalyticPhysicalTrial g d f):ℂ  →  Vec4:=
  analyticRawQ g f T.mixed.Q
def analyticTrialCutQ {g d:ℝ}{f:Fin 4  →  ℂ  →  ℂ}(T:AnalyticPhysicalTrial g d f):Bool  →  ℝ  →  Vec4:=
  analyticCutQRaw g f T.mixed.Q

def analyticRootDomain(g R:ℝ):Set ℂ:=rootDomain g ∩ {x:ℂ|‖x⁻¹^2‖<R}

theorem analytic_rootDomain_nhds(g R:ℝ)(x:ℂ)(X:x∈analyticRootDomain g R):
    analyticRootDomain g R∈𝓝 x:=by
  have A:ContinuousAt (fun y:ℂ => y⁻¹^2) x:=(continuousAt_id.inv₀ X.1.1).pow _
  exact inter_mem ((rootDomain_open g).mem_nhds X.1)
    (A.norm.eventually_lt continuousAt_const X.2)

theorem analytic_laurentRoot_diff(f:Fin 4  →  ℂ  →  ℂ)(R:ℝ)(F:∀a w,‖w‖<R → AnalyticAt ℂ (f a) w)
    (x:ℂ)(X:x≠0)(W:‖x⁻¹^2‖<R)(a:Fin 4):
    DifferentiableAt ℂ (fun y => laurentAtRoot f y a) x:=by
  have A:DifferentiableAt ℂ (fun y:ℂ => y⁻¹) x:=differentiableAt_id.inv X
  have B:DifferentiableAt ℂ (fun y:ℂ => y⁻¹^(kinMInt a)) x:=A.zpow (Or.inl (inv_ne_zero X))
  have C:DifferentiableAt ℂ (fun y:ℂ => y⁻¹^2) x:=A.pow _
  have D:DifferentiableAt ℂ (fun y => f a (y⁻¹^2)) x:=
    DifferentiableAt.comp (f:=fun y:ℂ => y⁻¹^2) (g:=f a) x (F a _ W).differentiableAt C
  exact B.mul D

theorem analytic_chiRoot_diff(f:Fin 4  →  ℂ  →  ℂ)(R:ℝ)(F:∀a w,‖w‖<R → AnalyticAt ℂ (f a) w)
    (x:ℂ)(X:x≠0)(W:‖x⁻¹^2‖<R)(a:Fin 4):
    DifferentiableAt ℂ (fun y => chiAction (laurentAtRoot f y) a) x:=by
  have A:=analytic_laurentRoot_diff f R F x X W
  fin_cases a
  · exact (A 3).neg
  · exact A 2
  · exact (A 1).neg
  · exact A 0

theorem analytic_raw_rootQ_diff(g R:ℝ)(f:Fin 4  →  ℂ  →  ℂ)(q:ℂ  →  Mat4)
    (F:∀a w,‖w‖<R → AnalyticAt ℂ (f a) w)(D:∀u,0<u.im → MatrixDiffAt q u)
    (x:ℂ)(X:x∈analyticRootDomain g R)(i:Fin 4):
    DifferentiableAt ℂ (fun y => analyticRootQRaw g f q y i) x:=by
  have A:DifferentiableAt ℂ (fun y:ℂ => rapidity g y+I/2) x:=(rapidity_diff g x X.1.1).add_const _
  have B:MatrixDiffAt (fun y => q (rapidity g y+I/2)) x:=
    matrixDiff_comp q (fun y => rapidity g y+I/2) x (D _ X.1.2) A
  exact downQ_diff (fun y => chiAction (laurentAtRoot f y)) (fun y => q (rapidity g y+I/2)) x
    (analytic_chiRoot_diff f R F x X.1.1 X.2) B i

theorem analytic_raw_rootQ_analytic(g R:ℝ)(f:Fin 4  →  ℂ  →  ℂ)(q:ℂ  →  Mat4)
    (F:∀a w,‖w‖<R → AnalyticAt ℂ (f a) w)(D:∀u,0<u.im → MatrixDiffAt q u)
    (x:ℂ)(X:x∈analyticRootDomain g R)(i:Fin 4):
    AnalyticAt ℂ (fun y => analyticRootQRaw g f q y i) x:=by
  have A:DifferentiableOn ℂ (fun y => analyticRootQRaw g f q y i) (analyticRootDomain g R):=
    fun y Y => (analytic_raw_rootQ_diff g R f q F D y Y i).differentiableWithinAt
  exact A.analyticAt (analytic_rootDomain_nhds g R x X)

theorem analytic_exteriorRay_domain(g R:ℝ)(G:0<g)(R1:1<R):exteriorRay⊆analyticRootDomain g R:=by
  intro x X
  refine ⟨exteriorRay_domain g G X,?_⟩
  obtain ⟨y,Y,rfl⟩:=X
  have J:1≤y:=Y
  have N:‖(y:ℂ)*I‖=y:=by rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  change ‖(((y:ℂ)*I)⁻¹)^2‖<R
  rw [norm_pow,norm_inv,N]
  have T:y⁻¹≤1:=inv_le_one_of_one_le₀ J
  have S:0≤y⁻¹:=by positivity
  nlinarith

#print axioms analytic_raw_rootQ_analytic
#print axioms analytic_exteriorRay_domain
end AdS5CFT4.Perturbative.QSC.MixedQ
