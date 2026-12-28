import AdS5CFT4.SUSY.PWMMInstantonToda
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Actual gradient superpotential in the selected nonproportional
trajectory; derivative is positive finite tangent norm, rather
than only a formal potential difference. -/
noncomputable section
namespace AdS5CFT4.SUSY.PWMM.Instanton
open MeasureTheory Filter
open scoped Topology

def va (r:ℝ):ℝ:=a r*(1-d₁ r+d₂ r)
def vb (r:ℝ):ℝ:=b r*(1-d₂ r+d₃ r)
def v₁ (r:ℝ):ℝ:=d₁ r-a r^2/2
def v₂ (r:ℝ):ℝ:=d₂ r+(a r^2-b r^2)/2
def v₃ (r:ℝ):ℝ:=d₃ r+b r^2/2
def potential (r:ℝ):ℝ:=
  (a r^2*(1-d₁ r+d₂ r)+b r^2*(1-d₂ r+d₃ r)+d₁ r^2+d₂ r^2+d₃ r^2)/2
def velSq (r:ℝ):ℝ:=va r^2+vb r^2+v₁ r^2+v₂ r^2+v₃ r^2

theorem potential_deriv {r:ℝ} (H:0<r):HasDerivAt potential (velSq r/r) r := by
  have A:=ladder_a H
  have B:=ladder_b H
  have D:=cartan₁ H
  have E:=cartan₂ H
  have F:=cartan₃ H
  have P:=((((A.pow 2).mul (((hasDerivAt_const r (1:ℝ)).sub D).add E)).add
      ((B.pow 2).mul (((hasDerivAt_const r (1:ℝ)).sub E).add F))).add (D.pow 2) |>.add (E.pow 2) |>.add (F.pow 2)).div_const 2
  convert P using 1
  · rfl
  unfold velSq va vb v₁ v₂ v₃
  simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,one_mul]
  field_simp [H.ne']
  ring

theorem positivity_vel (r:ℝ):0≤velSq r:=by unfold velSq;positivity

theorem smooth_density {r:ℝ} (H:0<r):ContinuousAt (fun x=>velSq x/x) r := by
  have A:ContinuousAt a r:=(ladder_a H).continuousAt
  have B:ContinuousAt b r:=(ladder_b H).continuousAt
  have D:ContinuousAt d₁ r:=(cartan₁ H).continuousAt
  have E:ContinuousAt d₂ r:=(cartan₂ H).continuousAt
  have F:ContinuousAt d₃ r:=(cartan₃ H).continuousAt
  have VA:ContinuousAt va r:=A.mul ((continuousAt_const.sub D).add E)
  have VB:ContinuousAt vb r:=B.mul ((continuousAt_const.sub E).add F)
  have V1:ContinuousAt v₁ r:=D.sub ((A.pow 2).div_const 2)
  have V2:ContinuousAt v₂ r:=E.add (((A.pow 2).sub (B.pow 2)).div_const 2)
  have V3:ContinuousAt v₃ r:=F.add ((B.pow 2).div_const 2)
  exact (((((VA.pow 2).add (VB.pow 2)).add (V1.pow 2)).add (V2.pow 2)).add (V3.pow 2)).div continuousAt_id H.ne'

theorem finite_r_action {l h:ℝ} (L:0<l) (H:0<h) :
    (∫r in l..h,velSq r/r)=potential h-potential l := by
  have J:∀r∈Set.uIcc l h,0<r:=by
    intro r hr
    exact lt_of_lt_of_le (lt_min L H) hr.1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr=>potential_deriv (J r hr))
    ((show ContinuousOn (fun x=>velSq x/x) (Set.uIcc l h) from
      fun r hr=>(smooth_density (J r hr)).continuousWithinAt).intervalIntegrable)

#print axioms potential_deriv
#print axioms finite_r_action
end AdS5CFT4.SUSY.PWMM.Instanton
