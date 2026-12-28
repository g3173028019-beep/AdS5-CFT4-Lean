import AdS5CFT4.Perturbative.QSCNLOMuExteriorBanks
import AdS5CFT4.Perturbative.QSCGammaPrimeStripAnalytic

/-! Final local analytic class of the common physical Γ′ μ
representative. All five original matrix rows holomorphic in
every noninteger horizontal strip by actual contour derivatives.
The global Pfaffian linear constraint is verified everywhere,
not only on the real bank. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Real Set
open AdS5CFT4.Perturbative.QSC.GammaPrime
open AdS5CFT4.Perturbative.QSC.SmallSpin (speriod yy primU poly13)
open AdS5CFT4.Perturbative.QSC (Mu pf)
set_option backward.isDefEq.respectTransparency false

theorem gammaExterior_holomorphic(g:ℝ)(k:ℤ)(d:Data):
    DifferentiableOn ℂ (gammaExterior g d) (imStrip k):=
  gammaPrime_strip_holomorphic g k _ (negCoeff_abs _ d.absSum)

theorem ge_period_diff:Differentiable ℂ speriod:=by unfold speriod Complex.sinh;fun_prop

theorem ge12_holomorphic(g:ℝ)(G:0<g)(ε:ℂ)(k:ℤ):
    DifferentiableOn ℂ (ge12 g G ε) (imStrip k):=by
  unfold ge12
  exact (differentiableOn_const (c:=_)).mul ((((differentiableOn_const (c:=_)).mul (gammaExterior_holomorphic g k (wpow 1))).add
    (gammaExterior_holomorphic g k (aData (2*π*g) (by positivity)))).sub
      (ge_period_diff.differentiableOn.mul (gammaExterior_holomorphic g k (wpow 2))))

theorem ge13_holomorphic(g:ℝ)(ε:ℂ)(k:ℤ):
    DifferentiableOn ℂ (ge13 g ε) (imStrip k):=by
  have P:Differentiable ℂ (poly13 g):=by unfold poly13;fun_prop
  unfold ge13
  exact (differentiableOn_const (c:=_)).mul (P.differentiableOn.sub
    ((differentiableOn_const (c:=_)).mul (gammaExterior_holomorphic g k (wpow 2))))

theorem ge14_holomorphic(g:ℝ)(G:0<g)(ε:ℂ)(k:ℤ):
    DifferentiableOn ℂ (ge14 g G ε) (imStrip k):=by
  have P:Differentiable ℂ (primU g):=by unfold primU yy;fun_prop
  have Y:Differentiable ℂ yy:=by unfold yy;fun_prop
  unfold ge14
  exact (ge12_holomorphic g G ε k).neg.add ((differentiableOn_const (c:=_)).mul
    (((gammaExterior_holomorphic g k (bData (2*π*g) (by positivity))).add
      ((differentiableOn_const (c:=_)).mul P.differentiableOn)).sub
        (ge_period_diff.differentiableOn.mul Y.differentiableOn)))

theorem ge24_holomorphic(g:ℝ)(G:0<g)(ε:ℂ)(k:ℤ):
    DifferentiableOn ℂ (ge24 g G ε) (imStrip k):=by
  have Y:Differentiable ℂ yy:=by unfold yy;fun_prop
  unfold ge24
  exact (differentiableOn_const (c:=_)).mul ((((differentiableOn_const (c:=_)).mul Y.differentiableOn).add
    (gammaExterior_holomorphic g k (cData (2*π*g) (by positivity)))).add
      (ge_period_diff.differentiableOn.mul
        (((differentiableOn_const (c:=_)).mul (gammaExterior_holomorphic g k (wpow 1))).add
          (gammaExterior_holomorphic g k (dData (2*π*g) (by positivity))))))

theorem ge34_holomorphic(g:ℝ)(G:0<g)(ε:ℂ)(k:ℤ):
    DifferentiableOn ℂ (ge34 g G ε) (imStrip k):=by
  unfold ge34
  exact ((differentiableOn_const (c:=_)).mul (ge14_holomorphic g G ε k)).add
    (ge_period_diff.differentiableOn.mul (ge13_holomorphic g ε k))

theorem gammaMu_linearPf(g:ℝ)(G:0<g)(ε u:ℂ):
    (gammaMu g G ε u).e-speriod u*(gammaMu g G ε u).b-2*(gammaMu g G ε u).c=0:=by
  unfold gammaMu ge34
  dsimp only
  ring

#print axioms ge12_holomorphic
#print axioms ge13_holomorphic
#print axioms ge14_holomorphic
#print axioms ge24_holomorphic
#print axioms ge34_holomorphic
#print axioms gammaMu_linearPf
end AdS5CFT4.Perturbative.QSC.NLOLaurent
