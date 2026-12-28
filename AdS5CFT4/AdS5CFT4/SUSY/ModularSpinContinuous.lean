import AdS5CFT4.SUSY.ModularSpinPhase
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-! An actual continuous half-phase for each fixed modular
transformation, without pretending that this choice is multiplicative
in M. The denominator cτ+d remains in one strict (upper/lower)
half-plane when c≠0; when c=0 it is constant. Thus taking its
actual complex square root gives a continuous function of τ. -/
noncomputable section
open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.SUSY.IIBSpin

lemma sqrt_complex_sq(z:ℂ):Complex.sqrt z^2=z:=by
 change (z^((2:ℂ)⁻¹))^2=z
 rw [←Complex.cpow_nat_mul]
 norm_num

lemma denom_sqrt_ne(M:SL(2,ℤ))(τ:ℍ):Complex.sqrt (denom M τ)≠0:=by
 intro H
 have E:=sqrt_complex_sq (denom M τ)
 rw [H,zero_pow (by decide:2≠0)] at E
 exact denom_ne_zero _ _ E.symm

lemma continuous_denom(M:SL(2,ℤ)):Continuous fun τ:ℍ=>denom M τ:=by
 simp only [ModularGroup.denom_apply]
 exact (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const

lemma continuous_denom_sqrt(M:SL(2,ℤ)):Continuous fun τ:ℍ=>Complex.sqrt (denom M τ):=by
 by_cases h:M 1 0=0
 · have E:(fun τ:ℍ=>Complex.sqrt (denom M τ))=(fun _=>Complex.sqrt (M 1 1:ℂ)):=by
    funext τ
    simp [ModularGroup.denom_apply,h]
   rw [E]
   exact continuous_const
 · apply continuous_iff_continuousAt.mpr
   intro τ
   have Hi:(denom M τ).im≠0:=by
    rw [ModularGroup.denom_apply]
    simp only [Complex.add_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,add_zero]
    exact mul_ne_zero (Int.cast_ne_zero.mpr h) τ.im_pos.ne'
   exact (Complex.continuousAt_sqrt (Or.inr Hi)).comp (x:=τ) (continuous_denom M).continuousAt

def chosenSpinLift(M:SL(2,ℤ))(τ:ℍ):ℂ:=(unitPhase (Complex.sqrt (denom M τ)))⁻¹

theorem continuous_chosen(M:SL(2,ℤ)):Continuous (chosenSpinLift M):=by
 have H:=continuous_denom_sqrt M
 have N:Continuous fun τ:ℍ=>((‖Complex.sqrt (denom M τ)‖:ℝ):ℂ):=
   Complex.continuous_ofReal.comp H.norm
 have J:Continuous fun τ:ℍ=>unitPhase (Complex.sqrt (denom M τ)):=
   H.div N (fun τ=>by exact_mod_cast norm_ne_zero_iff.mpr (denom_sqrt_ne M τ))
 exact J.inv₀ (fun τ=>unitPhase_nonzero (denom_sqrt_ne M τ))

theorem chosen_square(M:SL(2,ℤ))(τ:ℍ):IsSpinLift M τ (chosenSpinLift M τ):=by
 unfold IsSpinLift chosenSpinLift modularSpinSq
 rw [inv_pow,pow_two,←phase_mul _ _ (denom_sqrt_ne M τ) (denom_sqrt_ne M τ),←pow_two,sqrt_complex_sq]

#print axioms continuous_denom_sqrt
#print axioms continuous_chosen
#print axioms chosen_square
end AdS5CFT4.SUSY.IIBSpin
