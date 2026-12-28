import AdS5CFT4.Localization.WilsonRotatingProfile
/-! Actual S5 transverse Cartesian deformation of the rotating
Wilson string. Three equivalent independent transverse directions
exist; this module uses one real component. In conformal gauge the
original sphere embedding has norm one. Metric from differentiating
the genuine embedded curve, not assigning a fluctuation mass. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonRotating

def normY(y:ℝ):ℝ:=sqrt (1-y^2)
def sphereY(th ph y:ℝ):Fin 4→ℝ:=
  ![normY y*cos th,normY y*sin th*cos ph,normY y*sin th*sin ph,y]
def tangentY(th ph y T P V:ℝ):Fin 4→ℝ:=
  ![(-y*V/normY y)*cos th-normY y*sin th*T,
    (-y*V/normY y)*sin th*cos ph+normY y*cos th*T*cos ph-normY y*sin th*sin ph*P,
    (-y*V/normY y)*sin th*sin ph+normY y*cos th*T*sin ph+normY y*sin th*cos ph*P,V]

theorem normY_sq{y:ℝ}(H:y^2<1):normY y^2=1-y^2:=by
  unfold normY;rw [sq_sqrt (sub_nonneg.mpr H.le)]
theorem sphere_norm{th ph y:ℝ}(H:y^2<1):
    ∑i:Fin 4,(sphereY th ph y i)^2=1:=by
  simp [sphereY,Fin.sum_univ_four]
  have E:=normY_sq H
  have T:=sin_sq_add_cos_sq th
  have P:=sin_sq_add_cos_sq ph
  calc _=normY y^2*(cos th^2+sin th^2*(cos ph^2+sin ph^2))+y^2:=by ring
       _=1:=by rw [add_comm (cos ph^2),P,mul_one,add_comm (cos th^2),T,mul_one,E];ring

theorem normY_deriv{y V:ℝ}(H:y^2<1):
    HasDerivAt (fun ε:ℝ=>normY (y+ε*V)) (-y*V/normY y) 0:=by
  have D:HasDerivAt (fun ε:ℝ=>y+ε*V) V 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const V).const_add y
  have A:0<1-(y+0*V)^2:=by simpa using sub_pos.mpr H
  have F:=((D.pow 2).const_sub 1).sqrt (by exact ne_of_gt A)
  convert F using 1 <;> simp [normY] <;>ring

theorem actual_tangent{th ph y:ℝ}(H:y^2<1)(T P V:ℝ)(i:Fin 4):
    HasDerivAt (fun ε:ℝ=>sphereY (th+ε*T) (ph+ε*P) (y+ε*V) i)
      (tangentY th ph y T P V i) 0:=by
  have HT:HasDerivAt (fun ε:ℝ=>th+ε*T) T 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const T).const_add th
  have HP:HasDerivAt (fun ε:ℝ=>ph+ε*P) P 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const P).const_add ph
  have HV:HasDerivAt (fun ε:ℝ=>y+ε*V) V 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const V).const_add y
  have R:=normY_deriv (V:=V) H
  fin_cases i
  · convert R.mul HT.cos using 1
    · funext ε;simp [sphereY,Pi.mul_apply]
    · simp [tangentY];ring
  · convert (R.mul HT.sin).mul HP.cos using 1
    · funext ε;simp [sphereY,Pi.mul_apply]
    · simp [tangentY];ring
  · convert (R.mul HT.sin).mul HP.sin using 1
    · funext ε;simp [sphereY,Pi.mul_apply]
    · simp [tangentY];ring
  · simpa [sphereY,tangentY] using HV

theorem tangent_norm{th ph y:ℝ}(H:y^2<1)(T P V:ℝ):
    ∑i:Fin 4,(tangentY th ph y T P V i)^2=
      (1-y^2)*(T^2+sin th^2*P^2)+V^2/(1-y^2):=by
  have E:=normY_sq H
  have Q:0<normY y:=by unfold normY;positivity [sub_pos.mpr H]
  have A:y^2/ normY y^2+1=1/(1-y^2):=by rw [E];field_simp [sub_ne_zero.mpr H.ne.symm] <;>ring
  have rot(A B ph:ℝ):(A*cos ph-B*sin ph)^2+(A*sin ph+B*cos ph)^2=A^2+B^2:=by
    calc _=(A^2+B^2)*(sin ph^2+cos ph^2):=by ring
         _=_:=by rw [sin_sq_add_cos_sq,mul_one]
  simp only [tangentY,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three]
  let U:= -y*V/normY y
  let R:=normY y
  change (U*cos th-R*sin th*T)^2+(U*sin th*cos ph+R*cos th*T*cos ph-R*sin th*sin ph*P)^2+
    (U*sin th*sin ph+R*cos th*T*sin ph+R*sin th*cos ph*P)^2+V^2=_
  calc _=(U*cos th-R*T*sin th)^2+(((U*sin th+R*T*cos th)*cos ph-(R*sin th*P)*sin ph)^2+
        ((U*sin th+R*T*cos th)*sin ph+(R*sin th*P)*cos ph)^2)+V^2:=by ring
       _=(U*cos th-R*T*sin th)^2+(U*sin th+R*T*cos th)^2+(R*sin th*P)^2+V^2:=by rw [rot];ring
       _=(U^2+R^2*T^2)*(sin th^2+cos th^2)+R^2*sin th^2*P^2+V^2:=by ring
       _=R^2*(T^2+sin th^2*P^2)+V^2*(y^2/normY y^2+1):=by
          rw [sin_sq_add_cos_sq,mul_one]
          unfold U R
          ring
       _=_:=by unfold R;rw [A,E];ring

def transverseDensity(k s y dt ds:ℝ):ℝ:=
  (∑i:Fin 4,(tangentY (theta k s) 0 y 0 k dt i)^2)-
  (∑i:Fin 4,(tangentY (theta k s) 0 y (vT k s) 0 ds i)^2)
def transverseMass(k s:ℝ):ℝ:=k^2*(1-2/(cosh (k*s))^2)

theorem true_mass(k s:ℝ):k^2*sin (theta k s)^2-vT k s^2=transverseMass k s:=by
  have E:=sin_sq_add_cos_sq (theta k s)
  rw [cosT] at E
  unfold transverseMass vT
  rw [div_pow]
  linear_combination k^2*E

theorem true_density{k s y dt ds:ℝ}(H:y^2<1):
    transverseDensity k s y dt ds=(1-y^2)*transverseMass k s+(dt^2-ds^2)/(1-y^2):=by
  unfold transverseDensity
  rw [tangent_norm H,tangent_norm H,←true_mass]
  ring

theorem actual_quadratic(k s v dt ds:ℝ):
    Tendsto (fun ε:ℝ=>(transverseDensity k s (ε*v) (ε*dt) (ε*ds)-transverseDensity k s 0 0 0)/ε^2)
      (𝓝[≠]0) (𝓝 (dt^2-ds^2-transverseMass k s*v^2)):=by
  have C:ContinuousAt (fun ε:ℝ=> (dt^2-ds^2)/(1-(ε*v)^2)-transverseMass k s*v^2) 0:=by
    fun_prop (disch:=norm_num)
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have H:Tendsto (fun ε:ℝ=> (dt^2-ds^2)/(1-(ε*v)^2)-transverseMass k s*v^2)
    (𝓝[≠]0) (𝓝 (dt^2-ds^2-transverseMass k s*v^2)):=by simpa using T
  apply H.congr'
  have A:∀ᶠ ε in 𝓝[≠] (0:ℝ),(ε*v)^2<1:=by
    have E:ContinuousAt (fun ε:ℝ=>(ε*v)^2) 0:=by fun_prop
    exact (E.eventually_lt continuousAt_const (by simp : (0*v)^2<(1:ℝ))).filter_mono nhdsWithin_le_nhds
  filter_upwards [A,self_mem_nhdsWithin] with ε G Z
  have NE:ε≠0:=Z
  rw [true_density G,true_density (by norm_num : (0:ℝ)^2<1)]
  apply (eq_div_iff (pow_ne_zero _ NE)).2
  rw [show (ε*dt)^2-(ε*ds)^2=ε^2*(dt^2-ds^2) by ring,mul_div_assoc]
  ring

#print axioms actual_tangent
#print axioms tangent_norm
#print axioms actual_quadratic
end AdS5CFT4.Localization.WilsonRotating
