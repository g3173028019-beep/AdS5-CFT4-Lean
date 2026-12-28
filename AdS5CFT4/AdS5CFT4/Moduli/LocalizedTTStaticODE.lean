import AdS5CFT4.Moduli.LocalizedTTPhysicalRadial
/-! Scalar master differential expression for the selected l=1
static radial row, after imposing actual TT. The polynomialized
expression is valid even at the optical stationary radius. At that
radius the undivided radial equation plus TT additionally recovers
A from B and B″ with nonzero coefficient. Not a numerical shooting
theorem and not a claim of a GL threshold. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL

def massSquared1(L:ℝ):ℝ:=5/L^2
def timeCoeff(g:BackgroundJet):ℝ:=
  -g.fp^2/(2*g.f)+2*g.f/g.u^2+g.fpp-g.fp/g.u
def radialCoeff(g:BackgroundJet)(M:ℝ):ℝ:=
  g.fp^2/(2*g.f)+8*g.f/g.u^2-g.fp/g.u+M
def undividedRadial(g:BackgroundJet)(h:PerturbationJet)(M:ℝ):ℝ:=
  -g.f*h.Bpp-(g.fp+3*g.f/g.u)*h.Bp+
    radialCoeff g M*h.B+timeCoeff g*h.A

theorem undivided_equiv(g:BackgroundJet)(h:PerturbationJet)(M:ℝ)
    (tr:h.A+h.B+3*h.C=0):
    independentlyContracted g h+M*h.B=undividedRadial g h M:=by
  have e:h.C=-(h.A+h.B)/3:=by linarith
  unfold independentlyContracted undividedRadial timeCoeff radialCoeff
  rw [e]
  ring

def masterD(g:BackgroundJet):ℝ:=eliminationDenom g.f g.fp g.u
def masterPrincipal(g:BackgroundJet):ℝ:= -g.f*masterD g
def masterFirst(g:BackgroundJet):ℝ:=
  -(g.fp+3*g.f/g.u)*masterD g+timeCoeff g*(2*g.u*g.f)
def masterZero(g:BackgroundJet)(M:ℝ):ℝ:=
  radialCoeff g M*masterD g+timeCoeff g*(g.u*g.fp+8*g.f)
def polynomializedMaster(g:BackgroundJet)(M B Bp Bpp:ℝ):ℝ:=
  masterPrincipal g*Bpp+masterFirst g*Bp+masterZero g M*B
theorem undivided_master_identity {g:BackgroundJet}(up:0<g.u)(fp:0<g.f)
    (h:PerturbationJet)(M:ℝ)(tr:h.A+h.B+3*h.C=0)(dv:divValue g h=0):
    masterD g*(independentlyContracted g h+M*h.B)=
      polynomializedMaster g M h.B h.Bp h.Bpp:=by
  rw [undivided_equiv g h M tr]
  have e:= (actual_TT_elimination up fp tr).mp (show radialTT g.f g.fp g.u h.A h.B h.C h.Bp=0 from
    by simpa [divValue,a0,baseSlope,c0,div_eq_mul_inv,mul_assoc,radialTT] using dv)
  unfold polynomializedMaster masterPrincipal masterFirst masterZero undividedRadial masterD
  unfold eliminationNumer at e
  linear_combination (timeCoeff g)*e

theorem scalar_row_iff_off_pole {g:BackgroundJet}(up:0<g.u)(fp:0<g.f)
    (h:PerturbationJet)(M:ℝ)(tr:h.A+h.B+3*h.C=0)(dv:divValue g h=0)
    (noPole:masterD g≠0):
    independentlyContracted g h+M*h.B=0↔polynomializedMaster g M h.B h.Bp h.Bpp=0:=by
  rw [←undivided_master_identity up fp h M tr dv,mul_eq_zero]
  simp [noPole]

def physicalBg(L H u:ℝ):BackgroundJet:=
  sampledBackground (Global.F L (Global.mass L H)) (Global.FD L (Global.mass L H)) u
    (Global.FDD L (Global.mass L H) u)

theorem timeCoeff_at_pole {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)
    (pole:masterD (physicalBg L H u)=0):
    timeCoeff (physicalBg L H u)= -4/u^2:=by
  have up:=hp.trans hu
  have fp:=exterior_lapse_pos lp hp hu
  have dp:eliminationDenom (Global.F L (Global.mass L H) u)
      (Global.FD L (Global.mass L H) u) u=0:=pole
  have m:u^2=2*Global.mass L H:=by
    rw [uniform_denom lp up] at dp
    field_simp [up.ne'] at dp
    linarith
  have df:Global.FD L (Global.mass L H) u=2*Global.F L (Global.mass L H) u/u:=by
    apply (eq_div_iff up.ne').mpr
    unfold eliminationDenom at dp
    linarith only [dp,mul_comm u (Global.FD L (Global.mass L H) u)]
  unfold timeCoeff physicalBg sampledBackground
  dsimp only
  rw [df]
  have eq:Global.FDD L (Global.mass L H) u=
      2*Global.F L (Global.mass L H) u/u^2-4/u^2:=by
    unfold Global.FDD Global.F
    field_simp [up.ne',lp.ne']
    linear_combination (2*L^2)*m
  rw [eq]
  field_simp [up.ne',fp.ne'];ring

theorem compatible_pole_reconstruction {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)
    (h:PerturbationJet)(M:ℝ)(pole:masterD (physicalBg L H u)=0)
    (tr:h.A+h.B+3*h.C=0)(dv:divValue (physicalBg L H u) h=0)
    (row:independentlyContracted (physicalBg L H u) h+M*h.B=0):
    u*h.Bp+5*h.B=0∧
      h.A=( -u^2*Global.F L (Global.mass L H) u*h.Bpp+
         (33*Global.F L (Global.mass L H) u+M*u^2)*h.B)/4:=by
  let g:=physicalBg L H u
  have up:=hp.trans hu
  have fp:=exterior_lapse_pos lp hp hu
  have v:radialTT g.f g.fp u h.A h.B h.C h.Bp=0:=by
    simpa [g,divValue,a0,c0,baseSlope,radialTT,physicalBg,sampledBackground,div_eq_mul_inv,mul_assoc] using dv
  have h0:u*h.Bp+5*h.B=0:=TT_pole_compatibility up fp tr v pole
  have df:g.fp=2*g.f/u:=by
    apply (eq_div_iff up.ne').mpr
    unfold masterD eliminationDenom at pole
    change u*g.fp-2*g.f=0 at pole
    linarith only [pole,mul_comm u g.fp]
  have bp:h.Bp= -5*h.B/u:=by
    apply (eq_div_iff up.ne').mpr
    linarith only [h0,mul_comm u h.Bp]
  have coeff:=timeCoeff_at_pole lp hp hu pole
  have q:=row
  rw [undivided_equiv _ _ _ tr] at q
  change undividedRadial g h M=0 at q
  unfold undividedRadial radialCoeff at q
  rw [df,bp,show timeCoeff g= -4/u^2 from coeff] at q
  have gg:0<g.f:=fp
  rw [show g.u=u from rfl] at q
  field_simp [up.ne',gg.ne'] at q
  refine ⟨h0,?_⟩
  change h.A=(-u^2*g.f*h.Bpp+(33*g.f+M*u^2)*h.B)/4
  linear_combination -(1/4)*q
#print axioms scalar_row_iff_off_pole
#print axioms compatible_pole_reconstruction
end AdS5CFT4.Moduli.Localized.GL
