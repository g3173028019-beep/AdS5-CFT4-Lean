import AdS5CFT4.Moduli.D3ChargedSolution
/-! Real orthonormal exterior frame of the actual planar electric
RN AdS5 solution. Independent original ingoing metric/Maxwell/Ricci
components are pulled back onto the frame used by the ten-dimensional
Hopf coupling. Exterior lapse f>0; the singular static frame is not
asserted to extend across the horizon. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR
open Black Black.Ix Real
open scoped BigOperators

def RNframe(L r f:ℝ)(i:Fin 5):Black.Ix→ℝ
  | v=>if i=0∨i=1 then 1/sqrt f else 0
  | Black.Ix.r=>if i=1 then sqrt f else 0
  | x a=>if i=Fin.natAdd 2 a then L/r else 0
def pullRN(L r f:ℝ)(T:Black.Ix→Black.Ix→ℝ)(i j:Fin 5):ℝ:=
  sum5 fun a=>sum5 fun b=>T a b*RNframe L r f i a*RNframe L r f j b
def extSign(i:Fin 5):ℝ:=if i=0 then -1 else 1
def extMetric(i j:Fin 5):ℝ:=if i=j then extSign i else 0
def extElectric(E:ℝ)(i j:Fin 5):ℝ:=if i=0∧j=1 then E else if i=1∧j=0 then -E else 0
def extRicciDiag(L E:ℝ)(i:Fin 5):ℝ:=
  if i=0 then 4/L^2+E^2/3 else if i=1 then -4/L^2-E^2/3 else -4/L^2+E^2/6

theorem actual_RN_ortho {L r f:ℝ}(lp:0<L)(rp:0<r)(fp:0<f)(i j:Fin 5):
    pullRN L r f (metric L r f) i j=extMetric i j:=by
  have s:=sqrt_pos.2 fp
  fin_cases i <;>fin_cases j <;>
    simp [pullRN,RNframe,metric,sum5,extMetric,extSign,Fin.sum_univ_succ] <;>
    field_simp [lp.ne',rp.ne',s.ne'] <;>simp [sq_sqrt fp.le] <;>ring
theorem actual_RN_electric {L r f:ℝ}(fp:0<f)(E:ℝ)(i j:Fin 5):
    pullRN L r f (Charge.electric E) i j=extElectric (-E) i j:=by
  have s:=sqrt_pos.2 fp
  fin_cases i <;>fin_cases j <;>simp [pullRN,RNframe,Charge.electric,sum5,extElectric,Fin.sum_univ_succ] <;>
    field_simp [s.ne'] <;>ring

theorem actual_RN_frame_Ricci {L r H m a:ℝ}(lp:0<L)(rp:0<r)(fp:0<Charge.blackF L m a r)(i j:Fin 5):
    pullRN L r (Charge.blackF L m a r) (Black.ricci L (Charge.blackF L m a) r) i j=
      if i=j then extRicciDiag L (Charge.fluxE a r) i else 0:=by
  unfold pullRN
  simp_rw [Charge.charged_Einstein lp rp H m a]
  rw [show Charge.exF (Charge.phi H a) r=Charge.electric (Charge.fluxE a r) from
    funext₂ (Charge.exterior_electric (Charge.electric_gauge H a rp))]
  simp_rw [Charge.source_components]
  let f:=Charge.blackF L m a r
  let E:=Charge.fluxE a r
  change (sum5 fun a=>sum5 fun b => ((-4/L^2)*metric L r f a b+
    Charge.sourceCoeff L r f E a b)*RNframe L r f i a*RNframe L r f j b)=_
  have s:=sqrt_pos.2 fp
  have sf:sqrt f≠0:=s.ne'
  have fs:(sqrt f)^2=f:=sq_sqrt fp.le
  fin_cases i <;>fin_cases j <;>
    simp [RNframe,metric,sum5,Charge.sourceCoeff,extRicciDiag,Fin.sum_univ_succ] <;>
    field_simp [lp.ne',rp.ne',sf] <;> (try rw [fs]) <;> dsimp [E,f] <;> ring

#print axioms actual_RN_ortho
#print axioms actual_RN_electric
#print axioms actual_RN_frame_Ricci
end AdS5CFT4.Moduli.EqualR
