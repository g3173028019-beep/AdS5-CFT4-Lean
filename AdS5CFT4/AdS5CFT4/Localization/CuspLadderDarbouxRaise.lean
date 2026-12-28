import AdS5CFT4.Localization.CuspLadderDarbouxNorm
/-! Adjacent Pöschl–Teller potentials have a true raising intertwiner.
Its first-order factor is nonzero whenever E+v²/4 is nonzero;
therefore excited bound waves can be constructed at every admissible
integer level without asserting that a polynomial cannot vanish. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.LadderSpectrum
open AdS5CFT4.Perturbative.CuspLadder
open AdS5CFT4.Localization.LadderFinite

def raiseFun{v E:ℝ}(F:Wave v E)(x:ℝ):ℝ:=q (v+1) x*F.f x-F.f1 x
def raiseJet{v E:ℝ}(F:Wave v E)(x:ℝ):ℝ:=
    (E+(v+1)^2/4)*F.f x-q (v+1) x*raiseFun F x

lemma raise_first{v E:ℝ}(F:Wave v E)(x:ℝ):
    HasDerivAt (raiseFun F) (raiseJet F x) x:=by
  have H:=((q_deriv (v+1) x).mul (F.jet x)).sub (F.eqJet x)
  unfold raiseJet raiseFun
  apply H.congr_deriv
  have J:=well_plus (v+1) x
  rw [show v+1-1=v by ring] at J
  linear_combination (F.f x)*J

lemma raise_second{v E:ℝ}(F:Wave v E)(x:ℝ):
    HasDerivAt (raiseJet F) (-(E+well (v+1) x)*raiseFun F x) x:=by
  have H:=((F.jet x).const_mul (E+(v+1)^2/4)).sub ((q_deriv (v+1) x).mul (raise_first F x))
  unfold raiseJet
  apply H.congr_deriv
  have J:=well_minus (v+1) x
  simp only [raiseFun,raiseJet]
  linear_combination (q (v+1) x*F.f x-F.f1 x)*J

lemma raise_cont{v E:ℝ}(F:Wave v E):Continuous (raiseFun F):=
  continuous_iff_continuousAt.mpr (fun x=>(raise_first F x).continuousAt)
lemma raise_norm{v E:ℝ}(V:0 ≤ v+1)(F:Wave v E):
    Integrable (fun x=>(raiseFun F x)^2):=
  sq_sub_int (fun x=>q (v+1) x*F.f x) F.f1
    ((q_cont _).mul (wave_cont F)) (wave_grad_cont F)
    (sq_q_int _ V F.f (wave_cont F) F.mass_L1) F.grad_L1

def raiseWave{v E:ℝ}(V:0 ≤ v+1)(F:Wave v E):Wave (v+1) E where
  f:=raiseFun F
  f1:=raiseJet F
  jet:=raise_first F
  eqJet:=raise_second F
  mass_L1:=raise_norm V F
  grad_L1:=sq_sub_int (fun x=>(E+(v+1)^2/4)*F.f x) (fun x=>q (v+1) x*raiseFun F x)
    ((wave_cont F).const_mul _) ((q_cont _).mul (raise_cont F))
    (sq_scale_int F.f F.mass_L1 _)
    (sq_q_int _ V (raiseFun F) (raise_cont F) (raise_norm V F))

theorem raise_nonzero{v E:ℝ}(V:0 ≤ v+1)(F:Wave v E)(N:F.Nonzero)
    (C:E+(v+1)^2/4≠0):(raiseWave V F).Nonzero:=by
  by_contra H
  have Z:∀ x,raiseFun F x=0:=by
    intro x
    by_contra C
    exact H ⟨x,C⟩
  obtain ⟨x,X⟩:=N
  have J:raiseJet F x=0:=by
    have T:raiseFun F = fun _=>0:=funext Z
    have L:= (raise_first F x).deriv
    rw [T,deriv_const] at L
    exact L.symm
  unfold raiseJet at J
  rw [Z x,mul_zero,sub_zero] at J
  exact C ((mul_eq_zero.mp J).resolve_right X)

#print axioms raiseWave
#print axioms raise_nonzero
end AdS5CFT4.Localization.LadderSpectrum
