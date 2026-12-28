import AdS5CFT4.Perturbative.QSCNLOMuSourceRead

/-! Literal all-five Γ′ NLO μ cut values. They use the actual
negative Laurent source pieces and polynomial primitives, not
abstractly prescribed μ data. The genuine two-bank Γ′ value
produces precisely the original discontinuity in every row. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Real
open AdS5CFT4.Perturbative.QSC (Mu)
open AdS5CFT4.Perturbative.QSC.SmallSpin
  (uniformU speriod besselA besselB yy primU poly13 addMu jumpMu disc)
open AdS5CFT4.Perturbative.QSC.Curvature (circle)
set_option backward.isDefEq.respectTransparency false

def gb12(g:ℝ)(G:0<g)(ε z:ℂ):ℂ:=
  let c:=2*π*g
  ε^2*((besselA c+besselB c)*gammaBoundary g (wpow 1) z+
    gammaBoundary g (aData c (by positivity)) z-
    speriod (uniformU g z)*gammaBoundary g (wpow 2) z)

def gb13(g:ℝ)(ε z:ℂ):ℂ:=
  ε^2*(poly13 g (uniformU g z)-2*gammaBoundary g (wpow 2) z)

def gb14(g:ℝ)(G:0<g)(ε z:ℂ):ℂ:=
  let c:=2*π*g
  (-gb12 g G ε z)+ε^2*(gammaBoundary g (bData c (by positivity)) z+
    besselA c*primU g (uniformU g z)-speriod (uniformU g z)*yy (uniformU g z))

def gb24(g:ℝ)(G:0<g)(ε z:ℂ):ℂ:=
  let c:=2*π*g
  ε^2*((besselA c)^2*yy (uniformU g z)+gammaBoundary g (cData c (by positivity)) z+
    speriod (uniformU g z)*((besselB c-besselA c)*gammaBoundary g (wpow 1) z+
      gammaBoundary g (dData c (by positivity)) z))

def gb34(g:ℝ)(G:0<g)(ε z:ℂ):ℂ:=2*gb14 g G ε z+speriod (uniformU g z)*gb13 g ε z

def boundaryMu(g:ℝ)(G:0<g)(ε z:ℂ):Mu:=⟨gb12 g G ε z,gb13 g ε z,gb14 g G ε z,gb24 g G ε z,gb34 g G ε z⟩

theorem gb12_cut(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):
    gb12 g G ε (circle (-θ))-gb12 g G ε (circle θ)=src12 g G ε θ:=by
  let c:=2*π*g
  have C:0<c:=by dsimp [c];positivity
  change gb12 g G ε (circle (-θ))-gb12 g G ε (circle θ)=src12 g G ε θ
  have U:uniformU g (circle (-θ))=uniformU g (circle θ):=physU_even g θ
  have A:=gammaBoundary_diff g (wpow 1) (wpow_strictNeg (by decide)) θ
  have B:=gammaBoundary_diff g (wpow 2) (wpow_strictNeg (by decide)) θ
  have D:=gammaBoundary_diff g (aData c C) (aData_strictNeg c C) θ
  have Q:gb12 g G ε (circle (-θ))-gb12 g G ε (circle θ)=
      ε^2*((besselA c+besselB c)*(gammaBoundary g (wpow 1) (circle (-θ))-gammaBoundary g (wpow 1) (circle θ))+
      (gammaBoundary g (aData c C) (circle (-θ))-gammaBoundary g (aData c C) (circle θ))-
      physS g θ*(gammaBoundary g (wpow 2) (circle (-θ))-gammaBoundary g (wpow 2) (circle θ))) :=by
    unfold gb12 physS physU
    rw [U]
    ring
  rw [Q,A,B,D]
  have S:=src12_odd g G ε θ
  unfold src12 at S
  rw [physS_even] at S
  unfold src12
  linear_combination -S/2

theorem gb13_cut(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):
    gb13 g ε (circle (-θ))-gb13 g ε (circle θ)=src13 g ε θ:=by
  have U:uniformU g (circle (-θ))=uniformU g (circle θ):=physU_even g θ
  have B:=gammaBoundary_diff g (wpow 2) (wpow_strictNeg (by decide)) θ
  have Q:gb13 g ε (circle (-θ))-gb13 g ε (circle θ)=
      -2*ε^2*(gammaBoundary g (wpow 2) (circle (-θ))-gammaBoundary g (wpow 2) (circle θ)):=by
    unfold gb13
    rw [U]
    ring
  rw [Q,B]
  have S:=src13_odd g G ε θ
  unfold src13 at S
  rw [physU_even] at S
  unfold src13
  linear_combination -S/2

theorem gb14_cut(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):
    gb14 g G ε (circle (-θ))-gb14 g G ε (circle θ)=src14 g G ε θ:=by
  let c:=2*π*g
  have C:0<c:=by dsimp [c];positivity
  have U:uniformU g (circle (-θ))=uniformU g (circle θ):=physU_even g θ
  have B:=gammaBoundary_diff g (bData c C) (bData_strictNeg c C) θ
  have Q:gb14 g G ε (circle (-θ))-gb14 g G ε (circle θ)=
      -(gb12 g G ε (circle (-θ))-gb12 g G ε (circle θ))+
      ε^2*(gammaBoundary g (bData c C) (circle (-θ))-gammaBoundary g (bData c C) (circle θ)):=by
    unfold gb14
    rw [U]
    ring
  rw [Q,gb12_cut g G ε θ,B]
  have S:=src14_odd g G ε θ
  unfold src14 at S
  rw [src12_odd g G ε θ,physS_even,physU_even] at S
  unfold src14
  linear_combination -S/2

theorem gb24_cut(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):
    gb24 g G ε (circle (-θ))-gb24 g G ε (circle θ)=src24 g G ε θ:=by
  let c:=2*π*g
  have C:0<c:=by dsimp [c];positivity
  have U:uniformU g (circle (-θ))=uniformU g (circle θ):=physU_even g θ
  have A:=gammaBoundary_diff g (wpow 1) (wpow_strictNeg (by decide)) θ
  have B:=gammaBoundary_diff g (cData c C) (cData_strictNeg c C) θ
  have D:=gammaBoundary_diff g (dData c C) (dData_strictNeg c C) θ
  have Q:gb24 g G ε (circle (-θ))-gb24 g G ε (circle θ)=
      ε^2*((gammaBoundary g (cData c C) (circle (-θ))-gammaBoundary g (cData c C) (circle θ))+
      physS g θ*((besselB c-besselA c)*(gammaBoundary g (wpow 1) (circle (-θ))-gammaBoundary g (wpow 1) (circle θ))+
      (gammaBoundary g (dData c C) (circle (-θ))-gammaBoundary g (dData c C) (circle θ)))):=by
    unfold gb24 physS physU
    rw [U]
    ring
  rw [Q,A,B,D]
  have S:=src24_odd g G ε θ
  unfold src24 at S
  rw [physS_even] at S
  unfold src24
  linear_combination -S/2

theorem gb34_cut(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):
    gb34 g G ε (circle (-θ))-gb34 g G ε (circle θ)=src34 g G ε θ:=by
  have U:uniformU g (circle (-θ))=uniformU g (circle θ):=physU_even g θ
  unfold gb34 src34 physS physU
  rw [U,←gb14_cut g G ε θ,←gb13_cut g G ε θ]
  ring

theorem actual_boundary_mu_pf(g:ℝ)(G:0<g)(ε:ℂ):
    PhysicalPf g (boundaryMu g G ε):=by
  intro θ
  change gb34 g G ε (circle θ)-speriod (uniformU g (circle θ))*gb13 g ε (circle θ)-
    2*gb14 g G ε (circle θ)=0
  unfold gb34
  ring

theorem actual_boundary_mu_cut(g:ℝ)(G:0<g)(ε:ℂ):
    PhysicalCut g ε (boundaryMu g G ε):=by
  intro θ
  let c:=2*π*g
  let z:=circle θ
  change boundaryMu g G ε z⁻¹=addMu (boundaryMu g G ε z)
    (jumpMu (AdS5CFT4.Perturbative.QSC.SmallSpin.actualP c 1 ε z)
      (AdS5CFT4.Perturbative.QSC.SmallSpin.actualP c 1 ε z⁻¹))
  rw [←show circle (-θ)=z⁻¹ from physical_circle_reflect θ]
  obtain ⟨A,B,H,J,K,L⟩:=all_actual_source_read g G ε θ
  change src12 g G ε θ=disc c ε z 0 1 at A
  change src13 g ε θ=disc c ε z 0 2 at B
  change src14 g G ε θ=disc c ε z 0 3 at H
  change src24 g G ε θ=disc c ε z 1 3 at K
  change src34 g G ε θ=disc c ε z 2 3 at L
  have A':gb12 g G ε (circle (-θ))=gb12 g G ε z+disc c ε z 0 1:=by linear_combination gb12_cut g G ε θ + A
  have B':gb13 g ε (circle (-θ))=gb13 g ε z+disc c ε z 0 2:=by linear_combination gb13_cut g G ε θ + B
  have H':gb14 g G ε (circle (-θ))=gb14 g G ε z+disc c ε z 0 3:=by linear_combination gb14_cut g G ε θ + H
  have K':gb24 g G ε (circle (-θ))=gb24 g G ε z+disc c ε z 1 3:=by linear_combination gb24_cut g G ε θ + K
  have L':gb34 g G ε (circle (-θ))=gb34 g G ε z+disc c ε z 2 3:=by linear_combination gb34_cut g G ε θ + L
  unfold boundaryMu addMu jumpMu
  rw [A',B',H',K',L']
  rw [physical_circle_reflect]
  rfl

#print axioms actual_boundary_mu_pf
#print axioms actual_boundary_mu_cut
end AdS5CFT4.Perturbative.QSC.NLOLaurent
