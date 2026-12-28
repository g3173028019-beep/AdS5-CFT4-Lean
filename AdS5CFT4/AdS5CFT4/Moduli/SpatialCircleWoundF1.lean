import AdS5CFT4.Moduli.SpatialCircleCigar
import AdS5CFT4.Moduli.D3PolyakovTopology
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Classical F1 wound around the *contractible spatial* circle,
distinct from Kaluza–Klein momentum and the noncompact x-Wilson string.
At r>H its local coordinate lift is χ=nℓs. This is a genuine circle map
at each r, not a conserved topological winding state through the tip.
Physical constant string tension is an input. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle.Wound
open Matrix Real MeasureTheory Filter Set
open scoped Matrix Interval Topology
open unitInterval

def loop(ℓ:ℝ)(n:ℤ):Path ((0:ℝ):AddCircle ℓ) ((0:ℝ):AddCircle ℓ):=AddCircle.zsmulLoop ℓ 0 n
theorem loop_winding {ℓ:ℝ}[Fact (0<ℓ)](n:ℤ):
    AddCircle.windingNumber (p:=ℓ) (.of (.mk (loop ℓ n)))=n:=
  AddCircle.windingNumber_zsmulLoop (p:=ℓ) 0 n

def liftχ(ℓ:ℝ)(n:ℤ)(s:ℝ):ℝ:=(n:ℝ)*ℓ*s
theorem loop_lift(ℓ:ℝ)(n:ℤ)(s:I):loop ℓ n s=(liftχ ℓ n s:AddCircle ℓ):=by
  rw [loop,AddCircle.zsmulLoop_apply]
  simp [liftχ]
  rw [←AddCircle.coe_zsmul,zsmul_eq_mul]
  congr 1 <;>ring
theorem lift_jet(ℓ:ℝ)(n:ℤ)(s:ℝ):HasDerivAt (liftχ ℓ n) ((n:ℝ)*ℓ) s:=by
  unfold liftχ
  simpa using hasDerivAt_id s |>.const_mul ((n:ℝ)*ℓ)

def tangent(v b:ℝ):Matrix (Fin 5) (Fin 2) ℝ:=!![1,0;0,0;0,0;0,b;v,0]
def pullback(L H r v b:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  (tangent v b)ᵀ*Matrix.diagonal (metricDiag L H r)*tangent v b
def pot(L H r:ℝ):ℝ:=(r^4-H^4)/L^4

theorem actual_pullback(L H r v b:ℝ):
    pullback L H r v b=!![-r^2/L^2+v^2/F L H r,0;0,F L H r*b^2]:=by
  ext i j
  simp only [pullback,Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply]
  fin_cases i <;>fin_cases j <;> norm_num [tangent,metricDiag,AdS5CFT4.SUSY.SpatialSoliton.gDiag,
    Fin.sum_univ_succ] <;>ring

theorem actual_det {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(v b:ℝ):
    -(pullback L H r v b).det=b^2*(pot L H r-v^2):=by
  rw [actual_pullback,Matrix.det_fin_two_of]
  have E:F L H r*r^2/L^2=pot L H r:=by
    unfold F Black.lapse pot
    field_simp [lp.ne',(hp.trans hr).ne'] <;>ring
  have fn: F L H r≠0:=(lapse_pos lp hp hr).ne'
  field_simp [fn,lp.ne',(hp.trans hr).ne'] at E ⊢
  nlinarith only [congrArg (fun t:ℝ=> b^2*t) E]

def weight(T ℓ:ℝ)(n:ℤ):ℝ:=T*|(n:ℝ)*ℓ|
def NG(L H T ℓ:ℝ)(n:ℤ)(r v:ℝ):ℝ:=
    -(T*(∫s in (0:ℝ)..1,sqrt (-(pullback L H r v ((n:ℝ)*ℓ)).det)))
def lagrangian(L H W r v:ℝ):ℝ:= -W*sqrt (pot L H r-v^2)
def momentum(L H W r v:ℝ):ℝ:=W*v/sqrt (pot L H r-v^2)
def energy(L H W r v:ℝ):ℝ:=v*momentum L H W r v-lagrangian L H W r v

theorem actual_NG {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(T ℓ:ℝ)(n:ℤ)(v:ℝ):
    NG L H T ℓ n r v=lagrangian L H (weight T ℓ n) r v:=by
  unfold NG lagrangian weight
  rw [intervalIntegral.integral_const,sub_zero,one_smul,
    actual_det lp hp hr,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]
  ring

theorem pot_pos {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r):0<pot L H r:=by
  unfold pot
  exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ hr hp.le (by decide:4≠0))) (by positivity)
theorem pot_jet {L H r:ℝ}(lp:0<L):HasDerivAt (pot L H) (4*r^3/L^4) r:=by
  have J:=(((hasDerivAt_pow 4 r).sub_const (H^4)).div_const (L^4))
  unfold pot
  simpa using J

theorem actual_momentum(L H W r v:ℝ)(timelike:0<pot L H r-v^2):
    HasDerivAt (lagrangian L H W r) (momentum L H W r v) v:=by
  have J:=(((hasDerivAt_const v (pot L H r)).sub (hasDerivAt_pow 2 v)).sqrt timelike.ne').const_mul (-W)
  apply J.congr_deriv
  unfold momentum
  simp only [Pi.sub_apply]
  field_simp [(sqrt_pos.mpr timelike).ne'] <;>ring

theorem exact_energy(L H W r v:ℝ)(timelike:0<pot L H r-v^2):
    energy L H W r v=W*pot L H r/sqrt (pot L H r-v^2):=by
  unfold energy momentum lagrangian
  field_simp [(sqrt_pos.mpr timelike).ne']
  rw [sq_sqrt timelike.le]
  ring
theorem mass_shell(L H W r v:ℝ)(timelike:0<pot L H r-v^2):
    energy L H W r v^2=pot L H r*(momentum L H W r v^2+W^2):=by
  rw [exact_energy _ _ _ _ _ timelike]
  unfold momentum
  rw [div_pow,div_pow,sq_sqrt timelike.le]
  field_simp [timelike.ne'] <;>ring

theorem actual_static_force {L H W r:ℝ}(lp:0<L)(hp:0<H)(wp:0<W)(hr:H<r):
    deriv (fun x=>lagrangian L H W x 0) r<0:=by
  have p:=pot_pos lp hp hr
  have J:=((pot_jet (H:=H) (r:=r) lp).sqrt p.ne').const_mul (-W)
  have E:(fun x=>lagrangian L H W x 0)=fun x=> -W*sqrt (pot L H x):=by
    funext x;simp [lagrangian]
  rw [E,J.deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos wp) (div_pos (by positivity [hp.trans hr]) (by positivity))

theorem static_energy_cap {L H W:ℝ}(lp:0<L):
    Tendsto (fun r=>energy L H W r 0) (𝓝[>] H) (𝓝 0):=by
  have E(r:ℝ):energy L H W r 0=W*sqrt (pot L H r):=by simp [energy,lagrangian]
  simp_rw [E]
  have C:Continuous (fun r=>W*sqrt (pot L H r)):=by unfold pot;fun_prop
  have T:Tendsto (fun r=>W*sqrt (pot L H r)) (𝓝[>]H) (𝓝 (W*sqrt (pot L H H))) :=
    C.continuousAt.continuousWithinAt.tendsto
  simpa [pot,lp.ne'] using T

#print axioms loop_winding
#print axioms actual_NG
#print axioms actual_momentum
#print axioms mass_shell
#print axioms actual_static_force
#print axioms static_energy_cap
end AdS5CFT4.Moduli.SpatialCircle.Wound
