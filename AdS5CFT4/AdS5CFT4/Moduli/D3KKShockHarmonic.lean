import AdS5CFT4.Moduli.D3KKShockFlux
/-! Separated harmonic profiles in the actual 10d null-shell shape
jump. The angular eigencondition is imposed at a true normal chart;
the round unit S5 polynomial harmonic spectrum is independently
proved in EqualRHopfHarmonic. Explicit degree 0 and degree 1
profiles below also follow from literal measured chart derivatives. -/
noncomputable section
namespace AdS5CFT4.Moduli.KKShock
open AdS5CFT4.Gauge.IIBLinear (shift)
open AdS5CFT4.Gauge.IIBLinear.GL (graphY graphY_origin graphY_actual_hessian delta)
open scoped BigOperators
abbrev Ext:=Fin 3→ℝ
abbrev Int:=Fin 5→ℝ
def external(x:Screen→ℝ):Ext:=fun i=>x (.inl i)
def internal(x:Screen→ℝ):Int:=fun i=>x (.inr i)

def part {J:Type*}[DecidableEq J] (f:(J→ℝ)→ℝ)(x:J→ℝ)(i:J):ℝ:=
  deriv (fun t=>f (shift x i t)) 0
def hess {J:Type*}[DecidableEq J](f:(J→ℝ)→ℝ)(x:J→ℝ)(i j:J):ℝ:=
  deriv (fun t=>part f (shift x i t) j) 0

def separated(P:Ext→ℝ)(Y:Int→ℝ)(x:Screen→ℝ):ℝ:=P (external x)*Y (internal x)

@[simp] theorem ext_left(x:Screen→ℝ)(i:Fin 3)(t:ℝ):
    external (shift x (.inl i) t)=shift (external x) i t:=by
  funext j; simp [external,shift]
@[simp] theorem ext_right(x:Screen→ℝ)(i:Fin 5)(t:ℝ):
    external (shift x (.inr i) t)=external x:=by
  funext j; simp [external,shift]
@[simp] theorem int_left(x:Screen→ℝ)(i:Fin 3)(t:ℝ):
    internal (shift x (.inl i) t)=internal x:=by
  funext j; simp [internal,shift]
@[simp] theorem int_right(x:Screen→ℝ)(i:Fin 5)(t:ℝ):
    internal (shift x (.inr i) t)=shift (internal x) i t:=by
  funext j; simp [internal,shift]

theorem part_left(P:Ext→ℝ)(Y:Int→ℝ)(x:Screen→ℝ)(i:Fin 3):
    part (separated P Y) x (.inl i)=part P (external x) i*Y (internal x):=by
  unfold part separated
  simp only [ext_left,int_left]
  rw [deriv_mul_const_field]

theorem part_right(P:Ext→ℝ)(Y:Int→ℝ)(x:Screen→ℝ)(i:Fin 5):
    part (separated P Y) x (.inr i)=P (external x)*part Y (internal x) i:=by
  unfold part separated
  simp only [ext_right,int_right]
  rw [deriv_const_mul_field]

theorem hess_left(P:Ext→ℝ)(Y:Int→ℝ)(x:Screen→ℝ)(i j:Fin 3):
    hess (separated P Y) x (.inl i) (.inl j)=hess P (external x) i j*Y (internal x):=by
  unfold hess
  simp only [part_left,ext_left,int_left]
  rw [deriv_mul_const_field]

theorem hess_right(P:Ext→ℝ)(Y:Int→ℝ)(x:Screen→ℝ)(i j:Fin 5):
    hess (separated P Y) x (.inr i) (.inr j)=P (external x)*hess Y (internal x) i j:=by
  unfold hess
  simp only [part_right,ext_right,int_right]
  rw [deriv_const_mul_field]

def lap {J:Type*}[Fintype J][DecidableEq J](f:(J→ℝ)→ℝ)(x:J→ℝ):ℝ:=∑i,hess f x i i

def point(x:Ext):Screen→ℝ:=Sum.elim x 0
def modeSq(l:ℕ):ℝ:=6+(l:ℝ)*((l:ℝ)+4)

theorem harmonic_junction(P:Ext→ℝ)(Y:Int→ℝ)(l:ℕ)(x:Ext)(V:ℝ)
    (eigen:lap Y 0=-(l:ℝ)*((l:ℝ)+4)*Y 0):
    actualJump V (separated P Y (point x)) (part (separated P Y) (point x))
      (hess (separated P Y) (point x))=Y 0*(lap P x-modeSq l*P x):=by
  rw [geometric_horizon_jump]
  simp_rw [hess_left,hess_right,←Finset.sum_mul,←Finset.mul_sum]
  have E:external (point x)=x:=rfl
  have I:internal (point x)=0:=rfl
  rw [E,I,show (∑i:Fin 3,hess P x i i)=lap P x from rfl,
    show (∑i:Fin 5,hess Y 0 i i)=lap Y 0 from rfl,eigen]
  unfold separated modeSq
  rw [E,I]
  ring

theorem l0_actual : lap (fun _:Int=>1) 0=0:=by
  simp [lap,hess,part]
theorem l1_actual : lap graphY 0=-(5:ℝ):=by
  unfold lap
  change (∑i:Fin 5,AdS5CFT4.Gauge.IIBLinear.GL.scalarSecond graphY 0 i i)=_
  simp [graphY_actual_hessian,delta]

theorem l1_original(P:Ext→ℝ)(x:Ext)(V:ℝ):
    actualJump V (separated P graphY (point x)) (part (separated P graphY) (point x))
      (hess (separated P graphY) (point x))=lap P x-11*P x:=by
  rw [harmonic_junction _ _ 1 _ _ (by rw [l1_actual,graphY_origin];norm_num),
    graphY_origin]
  norm_num [modeSq]

#print axioms hess_left
#print axioms hess_right
#print axioms harmonic_junction
#print axioms l0_actual
#print axioms l1_original
end AdS5CFT4.Moduli.KKShock
