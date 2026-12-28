import AdS5CFT4.Gauge.CartanChiralForms
import AdS5CFT4.Moduli.D3BlackEinstein
/-! Local rigid rotation in the original boosted EF black D3
zero-mode metric. Coordinates (v,r,x,y,z). u is the genuine unit
timelike velocity with u_x=−ωy,u_y=ωx; ω is the physical linear
vorticity in the rest frame, not an external magnetic source.
The exact ansatz is used as a local first-gradient expansion,
not claimed to solve Einstein at finite rotation. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanVortical
open Real Matrix
open AdS5CFT4.Gauge.CartanChiral
open AdS5CFT4.Moduli.Black (lapse)
def δ(i j:Idx):ℝ:=if i=j then 1 else 0
def eta(i j:Idx):ℝ:=if i=j then if i=0 then -1 else if i=1 then 0 else 1 else 0
def speedNorm (ω:ℝ)(P:Pnt):ℝ:=sqrt (1+ω^2*((P 2)^2+(P 3)^2))
def velocity (ω:ℝ)(P:Pnt):One:=![-speedNorm ω P,0,-ω*P 3,ω*P 2,0]
def upperVelocity (ω:ℝ)(P:Pnt):One:=![speedNorm ω P,0,-ω*P 3,ω*P 2,0]
theorem norm_sq (ω:ℝ)(P:Pnt):speedNorm ω P^2=1+ω^2*((P 2)^2+(P 3)^2):=by
  unfold speedNorm
  exact sq_sqrt (by positivity)
theorem t_unit (ω:ℝ)(P:Pnt):(∑i:Idx,velocity ω P i*upperVelocity ω P i)= -1:=by
  norm_num [Fin.sum_univ_succ,velocity,upperVelocity]
  rw [show -(speedNorm ω P*speedNorm ω P)= -(speedNorm ω P)^2 by ring,norm_sq]
  ring
def rest (r:ℝ):Pnt:=![0,r,0,0,0]
theorem rest_velocity (ω r:ℝ):velocity ω (rest r)=![-1,0,0,0,0]:=by
  funext i
  fin_cases i <;>norm_num [velocity,speedNorm,rest]
theorem rest_upper (ω r:ℝ):upperVelocity ω (rest r)=![1,0,0,0,0]:=by
  funext i
  fin_cases i <;>norm_num [upperVelocity,speedNorm,rest]
def metric (L H ω:ℝ)(P:Pnt)(i j:Idx):ℝ:=
  (P 1/L)^2*eta i j+((P 1/L)^2-lapse L H (P 1))*velocity ω P i*velocity ω P j-
    velocity ω P i*δ j 1-δ i 1*velocity ω P j
def inverse (L H ω:ℝ)(P:Pnt)(i j:Idx):ℝ:=
  (L/P 1)^2*(eta i j+upperVelocity ω P i*upperVelocity ω P j)+
    upperVelocity ω P i*δ j 1+δ i 1*upperVelocity ω P j+
    lapse L H (P 1)*δ i 1*δ j 1
theorem rest_metric (L H ω r:ℝ)(i j:Idx):
    metric L H ω (rest r) i j= if i=0∧j=0 then -lapse L H r else
      if (i=0∧j=1)∨(i=1∧j=0) then 1 else if i=j∧i≠0∧i≠1 then (r/L)^2 else 0:=by
  rw [metric,rest_velocity]
  fin_cases i <;>fin_cases j <;>norm_num [rest,δ,eta] <;>ring
theorem rest_inverse (L H ω r:ℝ)(i j:Idx):
    inverse L H ω (rest r) i j= if i=1∧j=1 then lapse L H r else
      if (i=0∧j=1)∨(i=1∧j=0) then 1 else if i=j∧i≠0∧i≠1 then (L/r)^2 else 0:=by
  rw [inverse,rest_upper]
  fin_cases i <;>fin_cases j <;>norm_num [rest,δ,eta] <;>ring
theorem true_rest_inverse {L H ω r:ℝ}(lp:0<L)(rp:0<r)(i j:Idx):
    (∑k:Idx,metric L H ω (rest r) i k*inverse L H ω (rest r) k j)=δ i j:=by
  simp_rw [rest_metric,rest_inverse]
  fin_cases i <;>fin_cases j <;>norm_num [Fin.sum_univ_succ,δ] <;>
    field_simp [lp.ne',rp.ne'] <;>ring
theorem actual_rotation_speed (ω r:ℝ)(k:Idx):
    spaceD (speedNorm ω) (rest r) k=0:=by
  have Z:HasDerivAt (fun x:ℝ=>sqrt (1+ω^2*x^2)) 0 0:=by
    have D:HasDerivAt (fun x:ℝ=>1+ω^2*x^2) 0 0:=by
      simpa using (((hasDerivAt_pow 2 (0:ℝ)).const_mul (ω^2)).const_add 1)
    simpa using D.sqrt (by norm_num)
  fin_cases k <;>norm_num [spaceD,speedNorm,rest,Function.update_apply,Z.deriv,deriv_const]
theorem original_velocity_jet (ω r:ℝ)(k i:Idx):
    spaceD (fun P=>velocity ω P i) (rest r) k=
      -ω*δ i 2*δ k 3+ω*δ i 3*δ k 2:=by
  have Z:=actual_rotation_speed ω r k
  fin_cases i
  · unfold velocity
    change deriv (fun s=> -speedNorm ω (Function.update (rest r) k s)) ((rest r) k)=_
    change deriv (-(fun s=>speedNorm ω (Function.update (rest r) k s))) ((rest r) k)=_
    rw [deriv.neg]
    change -spaceD (speedNorm ω) (rest r) k=_
    rw [Z]
    simp [δ]
  all_goals fin_cases k <;>norm_num [spaceD,velocity,rest,δ,Function.update_apply,deriv_const]
theorem true_vorticity (ω r:ℝ):
    (spaceD (fun P=>velocity ω P 3) (rest r) 2-spaceD (fun P=>velocity ω P 2) (rest r) 3)/2=ω:=by
  rw [original_velocity_jet,original_velocity_jet]
  norm_num [δ] <;>ring
#print axioms t_unit
#print axioms true_rest_inverse
#print axioms true_vorticity
end AdS5CFT4.Gauge.CartanVortical
