import AdS5CFT4.Perturbative.QSCNLOSourceSmooth
import AdS5CFT4.Perturbative.SmoothCircleFourierReadback

/-! Actual four first-order P amplitudes on the reciprocal
circle, from the explicitly constructed cut-continuous Γ′
μ representative and its smooth measured source. All three
previous physical-source assumptions (cut jump, linear Pf,
and ℓ¹ readback) are now discharged. This is the nonpositive
Laurent boundary representative, not yet the global
asymptotic zero-mode selection for integer-spin QSC. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Real
open AdS5CFT4.Perturbative.QSC.SmallSpin (rhsP actualP uniformU speriod)
open AdS5CFT4.Perturbative.QSC.Curvature (circle)
set_option backward.isDefEq.respectTransparency false

def physicalRdata(g:ℝ)(G:0<g)(ε:ℂ)(i:Fin 4):Data:=
  smoothData (physicalR g G ε i) (physicalR_smooth g G ε i) (physicalR_periodic g G ε i)

def actualSourceRows(g:ℝ)(G:0<g)(ε:ℂ):SourceRows:=
  ⟨physicalRdata g G ε 0,physicalRdata g G ε 1,physicalRdata g G ε 2,physicalRdata g G ε 3⟩

theorem actual_source(g:ℝ)(G:0<g)(ε:ℂ):
    PhysicalSource g ε (boundaryMu g G ε) (actualSourceRows g G ε):=by
  intro θ
  have H:∀i:Fin 4,(physicalRdata g G ε i).read θ=physicalR g G ε i θ:=
    fun i=>smoothData_actual_read _ _ _ θ
  exact ⟨H 0,H 1,H 2,H 3⟩

theorem actual_NLO_P_complete(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):
    let r:=actualSourceRows g G ε
    let s:=speriod (uniformU g (circle θ))
    let v:=rhsP (boundaryMu g G ε (circle θ)) (actualP (2*π*g) 1 ε (circle θ))
    (p1data r).read (-θ)-(p1data r).read θ= -(p3data r).read θ+v 0 ∧
    (p2data r (physicalS g G)).read (-θ)+(p2data r (physicalS g G)).read θ=
      -(p4data r (physicalS g G)).read θ-s*(p1data r).read θ+v 1 ∧
    (p3data r).read (-θ)+(p3data r).read θ=v 2 ∧
    (p4data r (physicalS g G)).read (-θ)-(p4data r (physicalS g G)).read θ=
      s*(p3data r).read θ+v 3:=
  physical_NLO_P_gluing g G ε _ _ (actual_source g G ε)
    (actual_boundary_mu_cut g G ε) (actual_boundary_mu_pf g G ε) θ

#print axioms actual_source
#print axioms actual_NLO_P_complete
end AdS5CFT4.Perturbative.QSC.NLOLaurent
