import AdS5CFT4.Perturbative.QSCNLOLaurentDataProjectors
import AdS5CFT4.Perturbative.QSCNLOPeriodData
import AdS5CFT4.Perturbative.QSCSmallSpinNLOReciprocal

/-! Construct the literal coupled twist-two four P¹ reciprocal
equations (1402.0871v3 Eq.4.27–30) by the measured H/K operations.
All intermediate Laurent data remain ℓ¹ and are true exterior
Cauchy projections. The remaining physical condition is the
actual globally continued μ¹ branch and correct asymptotic
zero-mode constraints, not formal solvability of this system. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex
open AdS5CFT4.Perturbative.QSC.ShortCut (slit)
open AdS5CFT4.Perturbative.QSC.Curvature (circle)
set_option backward.isDefEq.respectTransparency false

structure SourceRows where
  r1:Data
  r2:Data
  r3:Data
  r4:Data

def SourceRows.parity(r:SourceRows)(s:Data):Prop:=
  ∀θ:ℝ,r.r1.read (-θ)= -r.r1.read θ+r.r3.read θ ∧
    r.r2.read (-θ)=r.r2.read θ+r.r4.read θ+s.read θ*r.r1.read θ ∧
    r.r3.read (-θ)=r.r3.read θ ∧
    r.r4.read (-θ)= -r.r4.read θ-s.read θ*r.r3.read θ

def p3data(r:SourceRows):Data:=r.r3.H
def h1data(r:SourceRows):Data:=r.r1.sub (p3data r)
def p1data(r:SourceRows):Data:=(h1data r).K
def h4data(r:SourceRows)(s:Data):Data:=(s.mul (p3data r)).add r.r4
def p4data(r:SourceRows)(s:Data):Data:=(h4data r s).K
def h2data(r:SourceRows)(s:Data):Data:=r.r2.sub ((p4data r s).add (s.mul (p1data r)))
def p2data(r:SourceRows)(s:Data):Data:=(h2data r s).H

theorem actual_row3(r:SourceRows)(s:Data)(R:r.parity s)(θ:ℝ):
    (p3data r).read (-θ)+(p3data r).read θ=r.r3.read θ:=by
  unfold p3data
  exact r.r3.H_even (fun t=>(R t).2.2.1) θ

theorem h1_odd(r:SourceRows)(s:Data)(R:r.parity s)(θ:ℝ):
    (h1data r).read (-θ)= -(h1data r).read θ:=by
  unfold h1data
  rw [Data.read_sub,Data.read_sub,(R θ).1]
  linear_combination -actual_row3 r s R θ

theorem actual_row1(r:SourceRows)(s:Data)(R:r.parity s)(θ:ℝ):
    (p1data r).read (-θ)-(p1data r).read θ= -(p3data r).read θ+r.r1.read θ:=by
  unfold p1data
  rw [Data.K_odd _ (h1_odd r s R)]
  unfold h1data
  rw [Data.read_sub]
  ring

theorem h4_odd(r:SourceRows)(s:Data)(R:r.parity s)(S:∀θ,s.read (-θ)=s.read θ)(θ:ℝ):
    (h4data r s).read (-θ)= -(h4data r s).read θ:=by
  unfold h4data
  simp only [Data.read_add,Data.read_mul,S,(R θ).2.2.2]
  linear_combination s.read θ*actual_row3 r s R θ

theorem actual_row4(r:SourceRows)(s:Data)(R:r.parity s)(S:∀θ,s.read (-θ)=s.read θ)(θ:ℝ):
    (p4data r s).read (-θ)-(p4data r s).read θ=s.read θ*(p3data r).read θ+r.r4.read θ:=by
  unfold p4data
  rw [Data.K_odd _ (h4_odd r s R S)]
  unfold h4data
  rw [Data.read_add,Data.read_mul]

theorem h2_even(r:SourceRows)(s:Data)(R:r.parity s)(S:∀θ,s.read (-θ)=s.read θ)(θ:ℝ):
    (h2data r s).read (-θ)=(h2data r s).read θ:=by
  unfold h2data
  simp only [Data.read_sub,Data.read_add,Data.read_mul,S,(R θ).2.1]
  linear_combination -actual_row4 r s R S θ-s.read θ*actual_row1 r s R θ

theorem actual_row2(r:SourceRows)(s:Data)(R:r.parity s)(S:∀θ,s.read (-θ)=s.read θ)(θ:ℝ):
    (p2data r s).read (-θ)+(p2data r s).read θ=
      -(p4data r s).read θ-s.read θ*(p1data r).read θ+r.r2.read θ:=by
  unfold p2data
  rw [Data.H_even _ (h2_even r s R S)]
  unfold h2data
  rw [Data.read_sub,Data.read_add,Data.read_mul]
  ring

def physicalS(g:ℝ)(G:0<g):Data:=periodData (2*Real.pi*g) (by positivity)

theorem physical_S_read(g:ℝ)(G:0<g)(θ:ℝ):
    (physicalS g G).read θ=AdS5CFT4.Perturbative.QSC.SmallSpin.speriod
      (AdS5CFT4.Perturbative.QSC.SmallSpin.uniformU g (circle θ)):=
  physical_period_read g G θ

theorem all_actual_P_rows(g:ℝ)(G:0<g)(r:SourceRows)(R:r.parity (physicalS g G))(θ:ℝ):
    (p1data r).read (-θ)-(p1data r).read θ= -(p3data r).read θ+r.r1.read θ ∧
    (p2data r (physicalS g G)).read (-θ)+(p2data r (physicalS g G)).read θ=
      -(p4data r (physicalS g G)).read θ-(physicalS g G).read θ*(p1data r).read θ+r.r2.read θ ∧
    (p3data r).read (-θ)+(p3data r).read θ=r.r3.read θ ∧
    (p4data r (physicalS g G)).read (-θ)-(p4data r (physicalS g G)).read θ=
      (physicalS g G).read θ*(p3data r).read θ+r.r4.read θ:=by
  have S:∀t:ℝ,(physicalS g G).read (-t)=(physicalS g G).read t:=
    period_read_even _ _
  exact ⟨actual_row1 r _ R θ,actual_row2 r _ R S θ,actual_row3 r _ R θ,actual_row4 r _ R S θ⟩

def p3bulk(g:ℝ)(r:SourceRows)(u:ℂ):ℂ:=Hbulk g r.r3.coeff u
def p1bulk(g:ℝ)(r:SourceRows)(u:ℂ):ℂ:=Kbulk g (h1data r).coeff u
def p4bulk(g:ℝ)(r:SourceRows)(s:Data)(u:ℂ):ℂ:=Kbulk g (h4data r s).coeff u
def p2bulk(g:ℝ)(r:SourceRows)(s:Data)(u:ℂ):ℂ:=Hbulk g (h2data r s).coeff u

theorem all_actual_P_holomorphic(g:ℝ)(G:0<g)(r:SourceRows)(s:Data):
    DifferentiableOn ℂ (p1bulk g r) (slit g) ∧
    DifferentiableOn ℂ (p2bulk g r s) (slit g) ∧
    DifferentiableOn ℂ (p3bulk g r) (slit g) ∧
    DifferentiableOn ℂ (p4bulk g r s) (slit g):=
  ⟨Kbulk_holomorphic g G _ (h1data r).absSum,Hbulk_holomorphic g G _ (h2data r s).absSum,
    Hbulk_holomorphic g G _ r.r3.absSum,Kbulk_holomorphic g G _ (h4data r s).absSum⟩

#print axioms all_actual_P_rows
#print axioms all_actual_P_holomorphic
end AdS5CFT4.Perturbative.QSC.NLOLaurent
