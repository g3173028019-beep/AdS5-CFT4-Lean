import AdS5CFT4.Perturbative.QSCNLOBesselTailData

/-! Literal concrete ℓ¹ negative Laurent data for every decaying
piece in the actual five μ discontinuities. These data are built
from measured Bessel tails and true convolution, and the strictly
negative support is proved rather than presumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex
open AdS5CFT4.Perturbative.QSC.SmallSpin
  (besselA besselB regB Arem Brem Crem Drem tailRegular)
open AdS5CFT4.Perturbative.QSC.Curvature (mode mode_pow circle)
set_option backward.isDefEq.respectTransparency false

def wpow(n:ℕ):Data:=Data.monomial 1 (-(n:ℤ))

theorem wpow_nonPos(n:ℕ):(wpow n).nonPos:=Data.monomial_nonPos _ (by omega)
theorem wpow_strictNeg{n:ℕ}(N:0<n):(wpow n).strictNeg:=Data.monomial_strictNeg _ (by omega)

theorem wpow_read(n:ℕ)(θ:ℝ):(wpow n).read θ=((circle θ)⁻¹)^n:=by
  rw [wpow,Data.read_monomial,one_mul,←mode_pow,zpow_neg,zpow_natCast,←inv_pow]

theorem Data.nonPos_sub{c d:Data}(C:c.nonPos)(D:d.nonPos):(c.sub d).nonPos:=
  Data.nonPos_add C (Data.nonPos_scale _ D)

def vData(c:ℝ)(C:0<c):Data:=
  (Data.monomial (besselA c) 0).add ((wpow 2).mul (tailData c C 1))

theorem vData_nonPos(c:ℝ)(C:0<c):(vData c C).nonPos:=
  Data.nonPos_add (Data.monomial_nonPos _ (by decide))
    (Data.nonPos_mul (wpow_nonPos 2) (tailData_nonPos c C 1))

theorem vData_read(c:ℝ)(C:0<c)(θ:ℝ):(vData c C).read θ=regB c (circle θ)⁻¹:=by
  unfold vData regB
  rw [Data.read_add,Data.read_monomial,Data.read_mul,wpow_read,tailData_read]
  simp [AdS5CFT4.Perturbative.QSC.Curvature.mode]

def aData(c:ℝ)(C:0<c):Data:=
  (wpow 3).mul ((tailData c C 2).add (vData c C))
def bData(c:ℝ)(C:0<c):Data:=
  ((wpow 3).mul (tailData c C 1)).scale 2
def cData(c:ℝ)(C:0<c):Data:=
  (wpow 2).mul (((wpow 2).mul (((vData c C).mul (vData c C)).sub
    ((tailData c C 1).mul (tailData c C 1)))).add ((vData c C).scale (2*besselA c)))
def dData(c:ℝ)(C:0<c):Data:=
  (wpow 3).mul ((tailData c C 2).sub (vData c C))

theorem aData_strictNeg(c:ℝ)(C:0<c):(aData c C).strictNeg:=
  Data.strictNeg_mul (wpow_strictNeg (by decide)) (Data.nonPos_add (tailData_nonPos c C 2) (vData_nonPos c C))

theorem bData_strictNeg(c:ℝ)(C:0<c):(bData c C).strictNeg:=
  Data.strictNeg_scale _ (Data.strictNeg_mul (wpow_strictNeg (by decide)) (tailData_nonPos c C 1))

theorem cData_strictNeg(c:ℝ)(C:0<c):(cData c C).strictNeg:=
  Data.strictNeg_mul (wpow_strictNeg (by decide))
    (Data.nonPos_add (Data.nonPos_mul (wpow_nonPos 2)
      (Data.nonPos_sub (Data.nonPos_mul (vData_nonPos c C) (vData_nonPos c C))
        (Data.nonPos_mul (tailData_nonPos c C 1) (tailData_nonPos c C 1))))
      (Data.nonPos_scale _ (vData_nonPos c C)))

theorem dData_strictNeg(c:ℝ)(C:0<c):(dData c C).strictNeg:=
  Data.strictNeg_mul (wpow_strictNeg (by decide)) (Data.nonPos_sub (tailData_nonPos c C 2) (vData_nonPos c C))

theorem aData_read(c:ℝ)(C:0<c)(θ:ℝ):
    (aData c C).read θ=((circle θ)⁻¹)^2*Arem c (circle θ)⁻¹:=by
  unfold aData Arem
  rw [Data.read_mul,Data.read_add,wpow_read,tailData_read,vData_read]
  ring

theorem bData_read(c:ℝ)(C:0<c)(θ:ℝ):
    (bData c C).read θ=((circle θ)⁻¹)^2*Brem c (circle θ)⁻¹:=by
  unfold bData Brem
  rw [Data.read_scale,Data.read_mul,wpow_read,tailData_read]
  ring

theorem cData_read(c:ℝ)(C:0<c)(θ:ℝ):
    (cData c C).read θ=((circle θ)⁻¹)^2*Crem c (circle θ)⁻¹:=by
  unfold cData Crem
  simp only [Data.read_mul,Data.read_add,Data.read_sub,Data.read_scale,wpow_read,tailData_read,vData_read]
  ring

theorem dData_read(c:ℝ)(C:0<c)(θ:ℝ):
    (dData c C).read θ=((circle θ)⁻¹)^2*Drem c (circle θ)⁻¹:=by
  unfold dData Drem
  rw [Data.read_mul,Data.read_sub,wpow_read,tailData_read,vData_read]
  ring

#print axioms aData_read
#print axioms bData_read
#print axioms cData_read
#print axioms dData_read
end AdS5CFT4.Perturbative.QSC.NLOLaurent
