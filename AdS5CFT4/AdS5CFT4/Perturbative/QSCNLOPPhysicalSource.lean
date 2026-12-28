import AdS5CFT4.Perturbative.QSCNLOPReconstruction

/-! Bind the measured four-row P correction to the literal
source n=μ¹ on its reciprocal cut chart. The only assumptions
here are the actual μ¹ cut continuation and linear Pfaffian,
plus the measured source's ℓ¹ coefficients. The source parity
and every successive H/K solvability condition are conclusions. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Real
open AdS5CFT4.Perturbative.QSC (Mu)
open AdS5CFT4.Perturbative.QSC.SmallSpin (actualP uniformU speriod rhsP jumpMu addMu
  physical_nlo_rhs_reciprocal)
open AdS5CFT4.Perturbative.QSC.Curvature (circle mode mode_pow)
set_option backward.isDefEq.respectTransparency false

theorem physical_circle_reflect(θ:ℝ):circle (-θ)=(circle θ)⁻¹:=by
  unfold circle
  rw [mode_neg_arg,←mode_pow]
  simp [circle]

def PhysicalSource(g:ℝ)(ε:ℂ)(n:ℂ→Mu)(r:SourceRows):Prop:=
  ∀θ:ℝ,let z:=circle θ
    let p:=actualP (2*Real.pi*g) 1 ε z
    let v:=rhsP (n z) p
    r.r1.read θ=v 0 ∧ r.r2.read θ=v 1 ∧ r.r3.read θ=v 2 ∧ r.r4.read θ=v 3

def PhysicalCut(g:ℝ)(ε:ℂ)(n:ℂ→Mu):Prop:=
  ∀θ:ℝ,let z:=circle θ
    n z⁻¹=addMu (n z) (jumpMu (actualP (2*Real.pi*g) 1 ε z) (actualP (2*Real.pi*g) 1 ε z⁻¹))

def PhysicalPf(g:ℝ)(n:ℂ→Mu):Prop:=
  ∀θ:ℝ,let z:=circle θ
    (n z).e-speriod (uniformU g z)*(n z).b-2*(n z).c=0

theorem measured_physical_parity(g:ℝ)(G:0<g)(ε:ℂ)(n:ℂ→Mu)(r:SourceRows)
    (D:PhysicalSource g ε n r)(C:PhysicalCut g ε n)(P:PhysicalPf g n):
    r.parity (physicalS g G):=by
  intro θ
  let z:=circle θ
  have Z:z≠0:=by unfold z circle mode;exact Complex.exp_ne_zero _
  have H:=physical_nlo_rhs_reciprocal g G ε z Z (n z) (n z⁻¹) (P θ) (C θ)
  have A:=D θ
  have B:=D (-θ)
  dsimp only at H A B
  rw [physical_circle_reflect θ] at B
  rw [physical_S_read]
  exact ⟨by rw [B.1,A.1,A.2.2.1];exact H.1,
    by rw [B.2.1,A.2.1,A.2.2.2,A.1];exact H.2.1,
    by rw [B.2.2.1,A.2.2.1];exact H.2.2.1,
    by rw [B.2.2.2,A.2.2.2,A.2.2.1];exact H.2.2.2⟩

theorem physical_NLO_P_gluing(g:ℝ)(G:0<g)(ε:ℂ)(n:ℂ→Mu)(r:SourceRows)
    (D:PhysicalSource g ε n r)(C:PhysicalCut g ε n)(P:PhysicalPf g n)(θ:ℝ):
    let s:=speriod (uniformU g (circle θ))
    let v:=rhsP (n (circle θ)) (actualP (2*Real.pi*g) 1 ε (circle θ))
    (p1data r).read (-θ)-(p1data r).read θ= -(p3data r).read θ+v 0 ∧
    (p2data r (physicalS g G)).read (-θ)+(p2data r (physicalS g G)).read θ=
      -(p4data r (physicalS g G)).read θ-s*(p1data r).read θ+v 1 ∧
    (p3data r).read (-θ)+(p3data r).read θ=v 2 ∧
    (p4data r (physicalS g G)).read (-θ)-(p4data r (physicalS g G)).read θ=
      s*(p3data r).read θ+v 3:=by
  have H:=all_actual_P_rows g G r (measured_physical_parity g G ε n r D C P) θ
  have A:=D θ
  dsimp only at A ⊢
  rw [physical_S_read,A.1,A.2.1,A.2.2.1,A.2.2.2] at H
  exact H

#print axioms measured_physical_parity
#print axioms physical_NLO_P_gluing
end AdS5CFT4.Perturbative.QSC.NLOLaurent
