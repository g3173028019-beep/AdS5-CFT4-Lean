import AdS5CFT4.Perturbative.QSCKonishiTrueCutQ
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The actual cut Q_i is a restriction of a genuine
holomorphic function of the exterior Zhukovsky root,
on the domain where the same upper mixed Q(u+i/2)
is holomorphic. This handles cut-boundary uniqueness
without an assumed continuation of a boundary sample. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter Set BigOperators
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def rootDomain(g:ℝ):Set ℂ:={x|x≠0 ∧ 0<(rapidity g x+I/2).im}

theorem rapidity_diff(g:ℝ)(x:ℂ)(X:x≠0):DifferentiableAt ℂ (rapidity g) x:=by
  unfold rapidity
  have A:DifferentiableAt ℂ (fun y:ℂ=>y) x:=differentiableAt_id
  have B:DifferentiableAt ℂ (fun y:ℂ=>y⁻¹) x:=A.inv X
  exact (A.add B).const_mul _

theorem rootDomain_open(g:ℝ):IsOpen (rootDomain g):=by
  apply isOpen_iff_mem_nhds.mpr
  intro x X
  have A:ContinuousAt (fun y:ℂ=>rapidity g y+I/2) x:=(rapidity_diff g x X.1).continuousAt.add continuousAt_const
  have B:ContinuousAt (fun y:ℂ=>(rapidity g y+I/2).im) x:=ContinuousAt.comp
    (f:=fun y:ℂ=>rapidity g y+I/2) (g:=Complex.im) Complex.continuous_im.continuousAt A
  have J:∀ᶠ y in 𝓝 x,0<(rapidity g y+I/2).im:=continuousAt_const.eventually_lt B X.2
  filter_upwards [continuousAt_id.eventually_ne X.1,J] with y Y J
  exact ⟨Y,J⟩

theorem laurentRoot_diff(g d:ℝ)(c:Fin 4→Polynomial ℂ)(x:ℂ)(X:x≠0)(a:Fin 4):
    DifferentiableAt ℂ (fun y=>laurentAtRoot (trialLaurent g d c) y a) x:=by
  have A:DifferentiableAt ℂ (fun y:ℂ=>y⁻¹) x:=differentiableAt_id.inv X
  have B:DifferentiableAt ℂ (fun y:ℂ=>y⁻¹^(kinMInt a)) x:=A.zpow (Or.inl (inv_ne_zero X))
  have C:DifferentiableAt ℂ (fun y:ℂ=>y⁻¹^2) x:=A.pow _
  have D:DifferentiableAt ℂ (fun y=>trialLaurent g d c a (y⁻¹^2)) x:=
    DifferentiableAt.comp (f:=fun y:ℂ=>y⁻¹^2) (g:=trialLaurent g d c a) x
      (trialLaurent_differentiable g d c a _ ) C
  exact B.mul D

theorem chiRoot_diff(g d:ℝ)(c:Fin 4→Polynomial ℂ)(x:ℂ)(X:x≠0)(a:Fin 4):
    DifferentiableAt ℂ (fun y=>chiAction (laurentAtRoot (trialLaurent g d c) y) a) x:=by
  fin_cases a
  · exact (laurentRoot_diff g d c x X 3).neg
  · exact laurentRoot_diff g d c x X 2
  · exact (laurentRoot_diff g d c x X 1).neg
  · exact laurentRoot_diff g d c x X 0

theorem downQ_diff(r:ℂ→Vec4)(q:ℂ→Mat4)(x:ℂ)(R:∀a,DifferentiableAt ℂ (fun y=>r y a) x)
    (Q:MatrixDiffAt q x)(i:Fin 4):
    DifferentiableAt ℂ (fun y=>downQ (r y) (q y) i) x:=by
  unfold downQ
  simp only [Pi.neg_apply,vecMul,dotProduct,Fin.sum_univ_four]
  have V(a:Fin 4):DifferentiableAt ℂ (fun y=>r y a*q y a i) x:=(R a).mul (Q a i)
  exact ((((V 0).add (V 1)).add (V 2)).add (V 3)).neg

theorem raw_rootQ_diff(g d:ℝ)(c:Fin 4→Polynomial ℂ)(q:ℂ→Mat4)
    (D:∀u,0<u.im→MatrixDiffAt q u)(x:ℂ)(X:x∈rootDomain g)(i:Fin 4):
    DifferentiableAt ℂ (fun y=>rootQRaw g d c q y i) x:=by
  have A:DifferentiableAt ℂ (fun y:ℂ=>rapidity g y+I/2) x:=(rapidity_diff g x X.1).add_const _
  have B:MatrixDiffAt (fun y=>q (rapidity g y+I/2)) x:=
    matrixDiff_comp q (fun y=>rapidity g y+I/2) x (D _ X.2) A
  exact downQ_diff (fun y=>chiAction (laurentAtRoot (trialLaurent g d c) y))
    (fun y=>q (rapidity g y+I/2)) x (chiRoot_diff g d c x X.1) B i

theorem raw_rootQ_analytic(g d:ℝ)(c:Fin 4→Polynomial ℂ)(q:ℂ→Mat4)
    (D:∀u,0<u.im→MatrixDiffAt q u)(x:ℂ)(X:x∈rootDomain g)(i:Fin 4):
    AnalyticAt ℂ (fun y=>rootQRaw g d c q y i) x:=by
  have A:DifferentiableOn ℂ (fun y=>rootQRaw g d c q y i) (rootDomain g):=
    fun y Y=>(raw_rootQ_diff g d c q D y Y i).differentiableWithinAt
  exact A.analyticAt ((rootDomain_open g).mem_nhds X)

#print axioms raw_rootQ_analytic
end AdS5CFT4.Perturbative.QSC.MixedQ
