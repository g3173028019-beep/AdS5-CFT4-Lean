import AdS5CFT4.Perturbative.QSCNLOMuNegativeSources
import AdS5CFT4.Perturbative.QSCNLOMuGammaBoundary

/-! Literal five discontinuities on the physical reciprocal
circle expressed in the actual strict-negative Laurent atoms.
Only their finite polynomial/sinh pieces are kept separate,
as in the original QSC Σ construction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Real
open AdS5CFT4.Perturbative.QSC (Mu)
open AdS5CFT4.Perturbative.QSC.SmallSpin
  (besselA besselB uniformU speriod all_source_rows disc)
open AdS5CFT4.Perturbative.QSC.Curvature (circle mode)
set_option backward.isDefEq.respectTransparency false

def physU(g:ℝ)(θ:ℝ):ℂ:=uniformU g (circle θ)
def physS(g:ℝ)(θ:ℝ):ℂ:=speriod (physU g θ)

theorem physU_even(g:ℝ)(θ:ℝ):physU g (-θ)=physU g θ:=by
  unfold physU
  rw [physical_circle_reflect,AdS5CFT4.Perturbative.QSC.SmallSpin.xy_same_u]

theorem physS_even(g:ℝ)(θ:ℝ):physS g (-θ)=physS g θ:=by unfold physS;rw [physU_even]

theorem physU_ratio(g:ℝ)(G:0<g)(θ:ℝ):
    physU g θ/(g:ℂ)=circle θ+(circle θ)⁻¹:=by
  unfold physU uniformU
  field_simp [Complex.ofReal_ne_zero.mpr G.ne']

theorem physS_eq(g:ℝ)(θ:ℝ):
    physS g θ=Complex.sinh (((2*π*g:ℝ):ℂ)*(circle θ+(circle θ)⁻¹)):=by
  unfold physS physU uniformU speriod
  congr 1
  push_cast
  ring

def src12(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):ℂ:=
  let c:=2*π*g
  ε^2*((besselA c+besselB c)*(wpow 1).read θ+(aData c (by positivity)).read θ-
    physS g θ*(wpow 2).read θ)

def src13(g:ℝ)(ε:ℂ)(θ:ℝ):ℂ:=
  ε^2*((physU g θ/(g:ℂ))^2-2-2*(wpow 2).read θ)

def src14(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):ℂ:=
  let c:=2*π*g
  (-src12 g G ε θ)+ε^2*((bData c (by positivity)).read θ+
    besselA c*(physU g θ/(g:ℂ))-physS g θ)

def src24(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):ℂ:=
  let c:=2*π*g
  ε^2*((besselA c)^2+(cData c (by positivity)).read θ+
    physS g θ*((besselB c-besselA c)*(wpow 1).read θ+(dData c (by positivity)).read θ))

def src34(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):ℂ:=2*src14 g G ε θ+physS g θ*src13 g ε θ

theorem all_actual_source_read(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):
    let c:=2*π*g
    let z:=circle θ
    src12 g G ε θ=disc c ε z 0 1 ∧
    src13 g ε θ=disc c ε z 0 2 ∧
    src14 g G ε θ=disc c ε z 0 3 ∧
    src14 g G ε θ=disc c ε z 1 2 ∧
    src24 g G ε θ=disc c ε z 1 3 ∧
    src34 g G ε θ=disc c ε z 2 3:=by
  let c:=2*π*g
  have C:0<c:=by dsimp [c];positivity
  let z:=circle θ
  have Z:z≠0:=by unfold z circle mode;exact exp_ne_zero _
  obtain ⟨A,B,H,J,K,L⟩:=all_source_rows c ε z C Z
  dsimp only
  have X:src12 g G ε θ=disc c ε z 0 1:=by
    unfold src12
    dsimp only
    rw [wpow_read,wpow_read,aData_read,physS_eq,A] <;> simp only [pow_one] <;> rfl
  have Y:src13 g ε θ=disc c ε z 0 2:=by
    unfold src13
    rw [physU_ratio g G,wpow_read,B]
    change ε^2*((z+z⁻¹)^2-2-2*(z⁻¹)^2)=ε^2*(z^2-(z⁻¹)^2)
    field_simp [Z]
    ring
  have W:src14 g G ε θ=disc c ε z 0 3:=by
    unfold src14
    dsimp only
    rw [X,bData_read,physU_ratio g G,physS_eq,H]
  have V:src24 g G ε θ=disc c ε z 1 3:=by
    unfold src24
    dsimp only
    rw [cData_read,dData_read,wpow_read,physS_eq,K] <;> simp only [pow_one] <;> rfl
  exact ⟨X,Y,W,W.trans J.symm,V,by unfold src34;rw [W,Y,physS_eq,L]⟩

theorem disc_circle_odd(c:ℝ)(ε:ℂ)(θ:ℝ)(i j:Fin 4):
    disc c ε (circle (-θ)) i j= -disc c ε (circle θ) i j:=by
  rw [physical_circle_reflect]
  unfold disc
  rw [inv_inv]
  ring

theorem src12_odd(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):src12 g G ε (-θ)= -src12 g G ε θ:=by
  rw [(all_actual_source_read g G ε (-θ)).1,(all_actual_source_read g G ε θ).1,disc_circle_odd]
theorem src13_odd(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):src13 g ε (-θ)= -src13 g ε θ:=by
  rw [(all_actual_source_read g G ε (-θ)).2.1,(all_actual_source_read g G ε θ).2.1,disc_circle_odd]
theorem src14_odd(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):src14 g G ε (-θ)= -src14 g G ε θ:=by
  rw [(all_actual_source_read g G ε (-θ)).2.2.1,(all_actual_source_read g G ε θ).2.2.1,disc_circle_odd]
theorem src24_odd(g:ℝ)(G:0<g)(ε:ℂ)(θ:ℝ):src24 g G ε (-θ)= -src24 g G ε θ:=by
  rw [(all_actual_source_read g G ε (-θ)).2.2.2.2.1,(all_actual_source_read g G ε θ).2.2.2.2.1,disc_circle_odd]

#print axioms all_actual_source_read
end AdS5CFT4.Perturbative.QSC.NLOLaurent
