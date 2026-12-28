import AdS5CFT4.Gauge.STULongEFCurrent
import AdS5CFT4.Gauge.STULongFourierJets
/-! Actual Fourier EF metric-source current. Any real-linear
projection gives the already verified genuine real Lorentzian
current variation. All radial coefficients are regular at f=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
structure EFPertAt where
  h:CM
  dB:ℂ
  dx:ℂ
  ψ:ℂ
  ψD:ℂ
  s:ℂ
  k:ℂ
def efLambda(R c f:ℝ)(P:EFPertAt):ℂ:=
  (invK R c/2:ℝ) • (P.h 0 1+P.h 1 0)+(invF R c f/2:ℝ) • P.h 1 1+
    (invZ R/2:ℝ) • P.h 2 2+(-4:ℝ) • P.dB+(2:ℝ) • P.dx
def sourceV(R c f B x q:ℝ)(P:EFPertAt):ℂ:=
  (-baseVolume R c*Y B x*q*invK R c*invZ R:ℝ) • P.h 1 2
def sourceR(R c f B x q:ℝ)(P:EFPertAt):ℂ:=
  (-baseVolume R c*Y B x*q*invZ R:ℝ) •
    ((invK R c:ℝ) • P.h 0 2+(invF R c f:ℝ) • P.h 1 2)
def sourceZ(R c f B x q:ℝ)(P:EFPertAt):ℂ:=
  (baseVolume R c*Y B x*q*invZ R:ℝ) • (efLambda R c f P-(invZ R:ℝ) • P.h 2 2)
def principalV(R c B x:ℝ)(P:EFPertAt):ℂ:=
  (baseVolume R c*Y B x*invK R c:ℝ) • P.ψD
def principalR(R c f B x:ℝ)(P:EFPertAt):ℂ:=
  (baseVolume R c*Y B x*invF R c f:ℝ) • P.ψD+
    (baseVolume R c*Y B x*invK R c:ℝ) • (P.s*P.ψ)
def principalZ(R c B x:ℝ)(P:EFPertAt):ℂ:=
  (baseVolume R c*Y B x*invZ R:ℝ) • (Complex.I*P.k*P.ψ)
def projEFh(P:EFPertAt)(L:ℂ→ₗ[ℝ]ℝ):Mat:=fun i j=>L (P.h i j)
theorem proj_ef_lambda(R c f:ℝ)(P:EFPertAt)(L:ℂ→ₗ[ℝ]ℝ):
    L (efLambda R c f P)=efDil R c f (projEFh P L) (L P.dB) (L P.dx):=by
  simp only [efLambda,efDil,efTrace,projEFh,map_add,map_smul,smul_eq_mul]
  ring
theorem proj_ef_current(R c f B x q:ℝ)(P:EFPertAt)(L:ℂ→ₗ[ℝ]ℝ):
    let J:=baseVolume R c*Y B x
    L (principalV R c B x P+sourceV R c f B x q P)=
      J*(invK R c*L P.ψD-q*invK R c*invZ R*L (P.h 1 2))∧
    L (principalR R c f B x P+sourceR R c f B x q P)=
      J*(invK R c*L (P.s*P.ψ)+invF R c f*L P.ψD-q*invZ R*(invK R c*L (P.h 0 2)+invF R c f*L (P.h 1 2)))∧
    L (principalZ R c B x P+sourceZ R c f B x q P)=
      J*invZ R*(L (Complex.I*P.k*P.ψ)+q*(efDil R c f (projEFh P L) (L P.dB) (L P.dx)-invZ R*L (P.h 2 2))):=by
  dsimp only
  simp only [principalV,principalR,principalZ,sourceV,sourceR,sourceZ,map_add,map_sub,map_smul,smul_eq_mul,proj_ef_lambda]
  refine ⟨?_,?_,?_⟩ <;>ring
#print axioms proj_ef_lambda
#print axioms proj_ef_current
end AdS5CFT4.Gauge.STULongDual
