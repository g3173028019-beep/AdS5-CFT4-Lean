import AdS5CFT4.Localization.CuspLadderDarbouxNorm
/-! Actual lowering intertwiner H_v→H_(v−1) on genuine differentiable
L² waves; the first-order pair identities avoid assuming smoothness of
an arbitrary third derivative. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.LadderSpectrum
open AdS5CFT4.Perturbative.CuspLadder
open AdS5CFT4.Localization.LadderFinite

def lowerFun{v E:ℝ}(F:Wave v E)(x:ℝ):ℝ:=F.f1 x+q v x*F.f x
def lowerJet{v E:ℝ}(F:Wave v E)(x:ℝ):ℝ:=q v x*lowerFun F x-(E+v^2/4)*F.f x

lemma lower_first{v E:ℝ}(F:Wave v E)(x:ℝ):
    HasDerivAt (lowerFun F) (lowerJet F x) x:=by
  have H:=(F.eqJet x).add ((q_deriv v x).mul (F.jet x))
  unfold lowerJet lowerFun
  apply H.congr_deriv
  have J:=well_minus v x
  linear_combination -(F.f x)*J

lemma lower_second{v E:ℝ}(F:Wave v E)(x:ℝ):
    HasDerivAt (lowerJet F) (-(E+well (v-1) x)*lowerFun F x) x:=by
  have H:=((q_deriv v x).mul (lower_first F x)).sub ((F.jet x).const_mul (E+v^2/4))
  unfold lowerJet
  apply H.congr_deriv
  have J:=well_plus v x
  unfold lowerFun
  simp only [lowerJet,lowerFun]
  linear_combination (F.f1 x+q v x*F.f x)*J

lemma lower_cont{v E:ℝ}(F:Wave v E):Continuous (lowerFun F):=
  continuous_iff_continuousAt.mpr (fun x=>(lower_first F x).continuousAt)
lemma lower_norm{v E:ℝ}(V:0 ≤ v)(F:Wave v E):
    Integrable (fun x=>(lowerFun F x)^2):=
  sq_add_int F.f1 (fun x=>q v x*F.f x) (wave_grad_cont F)
    ((q_cont v).mul (wave_cont F)) F.grad_L1 (sq_q_int v V F.f (wave_cont F) F.mass_L1)

def lowerWave{v E:ℝ}(V:0 ≤ v)(F:Wave v E):Wave (v-1) E where
  f:=lowerFun F
  f1:=lowerJet F
  jet:=lower_first F
  eqJet:=lower_second F
  mass_L1:=lower_norm V F
  grad_L1:=sq_sub_int (fun x=>q v x*lowerFun F x) (fun x=>(E+v^2/4)*F.f x)
    ((q_cont v).mul (lower_cont F)) ((wave_cont F).const_mul _)
    (sq_q_int v V (lowerFun F) (lower_cont F) (lower_norm V F))
    (sq_scale_int F.f F.mass_L1 _)

theorem lower_zero_energy{v E:ℝ}(V:0 ≤ v)(F:Wave v E)(N:F.Nonzero)
    (H:¬(lowerWave V F).Nonzero):E= -(v^2/4):=by
  have Z:∀ x,lowerFun F x=0:=by
    intro x
    by_contra C
    exact H ⟨x,C⟩
  obtain ⟨x,X⟩:=N
  have J:lowerJet F x=0:=by
    have T:lowerFun F = fun _=>0:=funext Z
    have L:= (lower_first F x).deriv
    rw [T,deriv_const] at L
    exact L.symm
  unfold lowerJet at J
  rw [Z x,mul_zero,zero_sub,neg_eq_zero] at J
  have M: E+v^2/4=0:=(mul_eq_zero.mp J).resolve_right X
  linarith only [M]

#print axioms lowerWave
#print axioms lower_zero_energy
end AdS5CFT4.Localization.LadderSpectrum
