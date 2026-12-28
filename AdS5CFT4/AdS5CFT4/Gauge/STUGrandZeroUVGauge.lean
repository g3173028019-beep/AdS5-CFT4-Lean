import AdS5CFT4.Gauge.STUGrandZeroUVReadout
/-! Source-free external metric tangent in an asymptotically
radial-gauge-corrected chart. At u=1/r the physical static
metric components are Xuv/u² and −Fuv/u². An infinitesimal
coordinate displacement ξ^u=(Σδq_i)u³/6 removes their
order-u² normalized pure-radial-coordinate terms. The actual
corrected external tangent divided by u⁴ has a finite limit.
This does not require differentiating a previously established
pointwise FG expansion with respect to the solution parameter. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGrandZero
open Real Set Filter
open scoped Topology
namespace UVGauge
def sumDot(K:ℝ)(x z:Charge):ℝ:=qDot K x z 0+qDot K x z 1+qDot K x z 2
def Hy(K:ℝ)(x:Charge)(i:Fin 3)(y:ℝ):ℝ:=1+Q K x i*y
def Py(K:ℝ)(x:Charge)(y:ℝ):ℝ:=Hy K x 0 y*Hy K x 1 y*Hy K x 2 y
def lq(K:ℝ)(x:Charge)(y:ℝ):ℝ:=
  Q K x 0/Hy K x 0 y+Q K x 1/Hy K x 1 y+Q K x 2/Hy K x 2 y
def ld(K:ℝ)(x z:Charge)(y:ℝ):ℝ:=
  qDot K x z 0/Hy K x 0 y+qDot K x z 1/Hy K x 1 y+qDot K x z 2/Hy K x 2 y
def Xy(K:ℝ)(x:Charge)(y:ℝ):ℝ:=exp (log (Py K x y)/3)
def Dy(K:ℝ)(x:Charge)(y:ℝ):ℝ:=Py K x y-M K*y^2
def Ey(K:ℝ)(x:Charge)(y:ℝ):ℝ:=exp (-2*log (Py K x y)/3)
def Fy(K:ℝ)(x:Charge)(y:ℝ):ℝ:=Dy K x y*Ey K x y
def Xdy(K:ℝ)(x:Charge)(y:ℝ):ℝ:=Xy K x y*lq K x y/3
def Fdy(K:ℝ)(x:Charge)(y:ℝ):ℝ:=
  Ey K x y*(Py K x y*lq K x y-2*M K*y-2*Dy K x y*lq K x y/3)
def SX(K:ℝ)(x z:Charge)(y:ℝ):ℝ:=
  Xy K x y*ld K x z y/3+sumDot K x z/3*(y*Xdy K x y-Xy K x y)
def SF(K:ℝ)(x z:Charge)(y:ℝ):ℝ:=
  Ey K x y*(Py K x y-2*Dy K x y/3)*ld K x z y+
    sumDot K x z/3*(y*Fdy K x y-Fy K x y)
@[simp] theorem Hy_zero(K:ℝ)(x:Charge)(i:Fin 3):Hy K x i 0=1:=by simp [Hy]
@[simp] theorem Py_zero(K:ℝ)(x:Charge):Py K x 0=1:=by simp [Py]
@[simp] theorem Xy_zero(K:ℝ)(x:Charge):Xy K x 0=1:=by simp [Xy]
@[simp] theorem Dy_zero(K:ℝ)(x:Charge):Dy K x 0=1:=by simp [Dy]
@[simp] theorem Ey_zero(K:ℝ)(x:Charge):Ey K x 0=1:=by simp [Ey]
@[simp] theorem Fy_zero(K:ℝ)(x:Charge):Fy K x 0=1:=by simp [Fy]
@[simp] theorem ld_zero(K:ℝ)(x z:Charge):ld K x z 0=sumDot K x z:=by simp [ld,sumDot]
theorem Hy_pos(K:ℝ)(x:Charge)(y:ℝ)(h:0≤y)(i:Fin 3):0<Hy K x i y:=by
  unfold Hy;have N:=Q_nn K x i; positivity
theorem Py_pos(K:ℝ)(x:Charge)(y:ℝ)(h:0≤y):0<Py K x y:=by
  exact mul_pos (mul_pos (Hy_pos K x y h 0) (Hy_pos K x y h 1)) (Hy_pos K x y h 2)
theorem Hy_jet(K:ℝ)(x:Charge)(i:Fin 3)(y:ℝ):
    HasDerivAt (Hy K x i) (Q K x i) y:=by
  unfold Hy
  simpa only [mul_one] using ((hasDerivAt_id' y).const_mul (Q K x i)).const_add 1
theorem Py_jet(K:ℝ)(x:Charge){y:ℝ}(h:0≤y):
    HasDerivAt (Py K x) (Py K x y*lq K x y) y:=by
  unfold Py lq
  apply (((Hy_jet K x 0 y).fun_mul (Hy_jet K x 1 y)).fun_mul
    (Hy_jet K x 2 y)).congr_deriv
  field_simp [(Hy_pos K x y h 0).ne',(Hy_pos K x y h 1).ne',(Hy_pos K x y h 2).ne'] <;>ring
theorem logPy_jet(K:ℝ)(x:Charge){y:ℝ}(h:0≤y):
    HasDerivAt (fun s=>log (Py K x s)) (lq K x y) y:=by
  apply ((Py_jet K x h).log (Py_pos K x y h).ne').congr_deriv
  field_simp [(Py_pos K x y h).ne']
theorem Xy_jet(K:ℝ)(x:Charge){y:ℝ}(h:0≤y):HasDerivAt (Xy K x) (Xdy K x y) y:=by
  unfold Xdy Xy
  apply ((logPy_jet K x h).div_const 3).exp.congr_deriv
  ring
theorem Fy_jet(K:ℝ)(x:Charge){y:ℝ}(h:0≤y):HasDerivAt (Fy K x) (Fdy K x y) y:=by
  unfold Fdy Fy Dy Ey
  have D:=(Py_jet K x h).sub ((hasDerivAt_pow 2 y).const_mul (M K))
  have E:=(((logPy_jet K x h).const_mul (-2)).div_const 3).exp
  apply (D.fun_mul E).congr_deriv
  simp only [Pi.sub_apply]
  ring
theorem actual_radial_X(K u:ℝ)(x:Charge):
    HasDerivAt (fun v=>Xuv K v x) (2*u*Xdy K x (u^2)) u:=by
  convert (Xy_jet K x (sq_nonneg u)).comp u (hasDerivAt_pow 2 u) using 1
  · funext v; rfl
  · ring
theorem actual_radial_F(K u:ℝ)(x:Charge):
    HasDerivAt (fun v=>Fuv K v x) (2*u*Fdy K x (u^2)) u:=by
  convert (Fy_jet K x (sq_nonneg u)).comp u (hasDerivAt_pow 2 u) using 1
  · funext v
    simp only [Function.comp_apply]
    unfold Fuv Fy Dy Ey Hp Py Hi Hy
    rw [←pow_mul,show 2*2=4 by norm_num]
  · ring
def ξ(K:ℝ)(x z:Charge)(u:ℝ):ℝ:=sumDot K x z*u^3/6
theorem actual_lie(K:ℝ)(x z:Charge){u:ℝ}(hu:0<u){f:ℝ→ℝ}{D:ℝ}(F:HasDerivAt f D u):
    u^2*(ξ K x z u*deriv (fun s=>f s/s^2) u)=
      (ξ K x z u)*(D-2*f u/u):=by
  have J:=F.div (hasDerivAt_pow 2 u) (pow_ne_zero _ hu.ne')
  have E:(f/(fun s:ℝ=>s^2))=(fun s=>f s/s^2):=rfl
  rw [E] at J
  rw [J.deriv]
  field_simp [hu.ne'];ring
theorem actual_X_cancel(K:ℝ)(x z:Charge){u:ℝ}(hu:0<u):
    deriv (fun t=>Xuv K u (path x z t)) 0+
      u^2*(ξ K x z u*deriv (fun s=>Xuv K s x/s^2) u)=u^2*SX K x z (u^2):=by
  rw [(Xuv_jet K u x z).deriv,actual_lie K x z hu (actual_radial_X K u x)]
  have E:Xuv K u x=Xy K x (u^2):=rfl
  have C:Xcoef K u x z=Xy K x (u^2)*ld K x z (u^2)/3:=rfl
  rw [E,C]
  unfold ξ SX
  field_simp [hu.ne'];ring
theorem actual_F_cancel(K:ℝ)(x z:Charge){u:ℝ}(hu:0<u):
    deriv (fun t=>Fuv K u (path x z t)) 0+
      u^2*(ξ K x z u*deriv (fun s=>Fuv K s x/s^2) u)=u^2*SF K x z (u^2):=by
  rw [(Fuv_jet K u x z).deriv,actual_lie K x z hu (actual_radial_F K u x)]
  have E:Fuv K u x=Fy K x (u^2):=by
    unfold Fuv Fy Dy Ey Hp Py Hi Hy
    rw [←pow_mul,show 2*2=4 by norm_num]
  have C:Fcoef K u x z=Ey K x (u^2)*(Py K x (u^2)-2*Dy K x (u^2)/3)*ld K x z (u^2):=by
    unfold Fcoef Ey Dy ls ld Hp Py Hi Hy
    rw [←pow_mul,show 2*2=4 by norm_num]
  rw [E,C]
  unfold ξ SF
  field_simp [hu.ne'];ring
theorem SX_zero(K:ℝ)(x z:Charge):SX K x z 0=0:=by simp [SX] <;>ring
theorem SF_zero(K:ℝ)(x z:Charge):SF K x z 0=0:=by simp [SF] <;>ring
#print axioms actual_X_cancel
#print axioms actual_F_cancel
end UVGauge
end AdS5CFT4.Gauge.STUGrandZero
