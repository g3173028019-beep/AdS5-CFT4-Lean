import AdS5CFT4.Gauge.STUGrandZeroHorizonRegular
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Strengthen the continuous horizon tangent to arbitrary
radial differentiability at the actual horizon and exterior.
The derivative expressions have no division by D=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGrandZero.Horizon
open Real AdS5CFT4.Moduli.STU
theorem smooth_r(K:ℝ)(x:Charge):ContDiff ℝ ⊤ (fun R=>r K R x):=by unfold r;fun_prop
theorem smooth_B(K:ℝ)(x:Charge)(i:Fin 3):ContDiff ℝ ⊤ (fun R=>B0 K R x i):=by
  unfold B0 AdS5CFT4.Moduli.STU.B;exact ((smooth_r K x).pow 2).add contDiff_const
theorem smooth_bDot(K:ℝ)(x z:Charge)(i:Fin 3):ContDiff ℝ ⊤ (fun R=>bDot K R x z i):=by
  unfold bDot;exact ((contDiff_const.mul (smooth_r K x)).mul contDiff_const).add contDiff_const
theorem smooth_P(K:ℝ)(x:Charge):ContDiff ℝ ⊤ (fun R=>P0 K R x):=
  ((smooth_B K x 0).mul (smooth_B K x 1)).mul (smooth_B K x 2)
theorem smooth_D(K:ℝ)(x:Charge):ContDiff ℝ ⊤ (fun R=>D0 K R x):=
  (smooth_P K x).sub (contDiff_const.mul ((smooth_r K x).pow 2))
theorem smooth_L {K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):ContDiffAt ℝ ⊤ (fun s=>Ldot K s x z) R:=by
  unfold Ldot
  exact ((((smooth_bDot K x z 0).contDiffAt.div (smooth_B K x 0).contDiffAt (B0_pos hK hR x 0).ne').add
    ((smooth_bDot K x z 1).contDiffAt.div (smooth_B K x 1).contDiffAt (B0_pos hK hR x 1).ne')).add
    ((smooth_bDot K x z 2).contDiffAt.div (smooth_B K x 2).contDiffAt (B0_pos hK hR x 2).ne'))
theorem smooth_root {K R:ℝ}(hK:0<K)(hR:0≤R)(x:Charge):ContDiffAt ℝ ⊤ (fun s=>root K s x) R:=by
  unfold root rootP
  have P:= (smooth_P K x).contDiffAt (x:=R)
  have L:= (P.log (P0_pos hK hR x).ne').div_const 6
  exact Real.contDiff_exp.contDiffAt.comp R L
theorem smooth_rootDot {K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):
    ContDiffAt ℝ ⊤ (fun s=>rootDot K s x z) R:=
  (((smooth_root hK hR x).mul (smooth_L hK hR x z)).div_const 6)
theorem smooth_dDot {K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):
    ContDiffAt ℝ ⊤ (fun s=>dDot K s x z) R:=by
  unfold dDot pDot
  exact (((smooth_P K x).contDiffAt.mul (smooth_L hK hR x z)).sub
    ((contDiff_const.mul ((contDiff_const.mul (smooth_r K x)).mul contDiff_const)).contDiffAt))
theorem actual_smooth_all {K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):
    ContDiffAt ℝ ⊤ (fun s=>xDot K s x z) R∧
    ContDiffAt ℝ ⊤ (fun s=>cDot K s x z) R∧
    ContDiffAt ℝ ⊤ (fun s=>fDot K s x z) R∧
    (∀i,ContDiffAt ℝ ⊤ (fun s=>scalarDot K s x z i) R)∧
    (∀i,ContDiffAt ℝ ⊤ (fun s=>aDot K s x z i) R):=by
  have root1:=smooth_root hK hR x
  have rd:=smooth_rootDot hK hR x z
  have r0:=root_pos (Q K x) (r K R x)
  have L:=smooth_L hK hR x z
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold xDot;exact (contDiffAt_const.mul root1).mul rd
  · unfold cDot
    exact ((contDiffAt_const.mul root1).sub ((smooth_r K x).contDiffAt.mul rd)).div
      (root1.pow 2) (pow_ne_zero _ r0.ne')
  · unfold fDot
    exact ((smooth_dDot hK hR x z).div (root1.pow 4) (pow_ne_zero _ r0.ne')).sub
      ((((smooth_D K x).contDiffAt.mul contDiffAt_const).mul rd).div (root1.pow 5) (pow_ne_zero _ r0.ne'))
  · intro i;unfold scalarDot
    exact (L.div_const 3).sub ((smooth_bDot K x z i).contDiffAt.div
      (smooth_B K x i).contDiffAt (B0_pos hK hR x i).ne')
  · intro i;unfold aDot
    have b0:=B0_pos hK hR x i
    have B1:ContDiffAt ℝ ⊤ (fun s=>B0 K s x i) R:=(smooth_B K x i).contDiffAt
    exact (contDiffAt_const.sub (contDiffAt_const.div B1 b0.ne')).add
      (((contDiffAt_const.mul (smooth_bDot K x z i).contDiffAt).div
        (B1.pow 2) (pow_ne_zero _ b0.ne')))
#print axioms actual_smooth_all
end AdS5CFT4.Gauge.STUGrandZero.Horizon
