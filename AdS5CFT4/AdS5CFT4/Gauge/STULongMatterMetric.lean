import AdS5CFT4.Gauge.STULongWarpFrame
import AdS5CFT4.Gauge.STULongDualMaxwell
/-! Matter weights directly from the original five-dimensional metric
and finite contractions. STU's canonical constrained scalars are
x_i=log X_i, Σx_i=0; potential −4/L² Σexp (−x_i).
All three electric F_i are supported on the physical 3D base. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULong
open Real Finset
open scoped BigOperators
def volume(B:ℝ):ℝ:=exp (-4*B)
def liftF(F0:N→N→ℝ)(i j:X):ℝ:=
  if hi:i.val<3 then if hj:j.val<3 then F0 ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0 else 0
def F5sq(B:ℝ)(F0:N→N→ℝ):ℝ:=
  ∑i:X,∑j:X,inverse B i i*inverse B j j*(liftF F0 i j)^2
def grad5sq(B:ℝ)(d:V):ℝ:=∑i:X,inverse B i i*(grad d i)^2
def U0(L B x:ℝ):ℝ:=4/L^2*exp (-4*B-x)
def grad3sq(d:V):ℝ:= -d 0^2+d 1^2+d 2^2
theorem volume_factor(B:ℝ):
    (∏i:X,exp (w i*B))=(volume B)^2:=by
  norm_num [volume,w,Fin.prod_univ_succ,←exp_add,←exp_nat_mul]
  congr 1;ring
theorem original_matter_F2(B:ℝ)(F0:N→N→ℝ):
    F5sq B F0=exp (8*B)*STULongDual.fsq F0:=by
  unfold F5sq STULongDual.fsq
  norm_num [inverse,δ,η,w,liftF,STULongDual.η,Fin.sum_univ_succ,←exp_add]
  have E:4*B+4*B=8*B:=by ring
  simp only [E] <;>ring
theorem original_scalar_kinetic(B:ℝ)(d:V):grad5sq B d=exp (4*B)*grad3sq d:=by
  norm_num [grad5sq,inverse,δ,η,w,grad,grad3sq,Fin.sum_univ_succ];ring
theorem scalar_weight(B:ℝ)(d:V):volume B*grad5sq B d=grad3sq d:=by
  rw [original_scalar_kinetic];unfold volume
  rw [←mul_assoc,←exp_add,show -4*B+4*B=0 by ring,exp_zero,one_mul]
theorem original_maxwell_weight(B x:ℝ)(F0:N→N→ℝ):
    volume B*(-exp (-2*x)/4*F5sq B F0)=
      -STULongDual.coupling B x/4*STULongDual.fsq F0:=by
  rw [original_matter_F2]
  unfold volume STULongDual.coupling
  rw [show 4*B-2*x=(-4*B)+(-2*x)+8*B by ring,exp_add,exp_add]
  ring
theorem potential_weight(L B x:ℝ):volume B*(4/L^2*exp (-x))=U0 L B x:=by
  unfold volume U0
  rw [show -4*B-x=-4*B+ -x by ring,exp_add];ring
-- CS vanishes identically in this physical sector: any four wedge
-- indices in the three-dimensional support repeat.
theorem no_CS_support(i j k l:X)(hi:i.val<3)(hj:j.val<3)(hk:k.val<3)(hl:l.val<3):
    i=j∨i=k∨i=l∨j=k∨j=l∨k=l:=by
  by_contra h
  push_neg at h
  have A:i.val≠j.val:=fun t=>h.1 (Fin.ext t)
  have B:i.val≠k.val:=fun t=>h.2.1 (Fin.ext t)
  have C:i.val≠l.val:=fun t=>h.2.2.1 (Fin.ext t)
  have D:j.val≠k.val:=fun t=>h.2.2.2.1 (Fin.ext t)
  have E:j.val≠l.val:=fun t=>h.2.2.2.2.1 (Fin.ext t)
  have F:k.val≠l.val:=fun t=>h.2.2.2.2.2 (Fin.ext t)
  omega
#print axioms original_maxwell_weight
#print axioms no_CS_support
end AdS5CFT4.Gauge.STULong
