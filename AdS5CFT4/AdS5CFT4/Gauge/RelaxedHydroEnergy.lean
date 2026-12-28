import AdS5CFT4.Gauge.RelaxedHydroPlane
/-! The actual local energy/flux identity for the full nine-component
linearized transient stress. This is a positive perturbative energy for
the effective model, not a microscopic energy functional of SYM. -/
noncomputable section
namespace AdS5CFT4.Gauge.RelaxedHydro.Plane
def squareP (a:Plane ℝ):ℝ:=3/2*a.p^2+2*(a.qy^2+a.qz^2+a.d^2+a.t^2)
def energy(w η τ:ℝ)(a:Plane ℝ):ℝ:=
  (a.e^2/(3*w)+w*(a.v^2+a.vy^2+a.vz^2)+τ/(2*η)*a.squareP)/2
def flux(a:Plane ℝ):ℝ:=a.e*a.v/3+a.p*a.v+a.qy*a.vy+a.qz*a.vz
def work(w η τ:ℝ)(a b:Plane ℝ):ℝ:=
  a.e*b.e/(3*w)+w*(a.v*b.v+a.vy*b.vy+a.vz*b.vz)+
  τ/(2*η)*(3/2*a.p*b.p+2*(a.qy*b.qy+a.qz*b.qz+a.d*b.d+a.t*b.t))
def fluxWork(a b:Plane ℝ):ℝ:=
  (a.e*b.v+b.e*a.v)/3+a.p*b.v+b.p*a.v+
  a.qy*b.vy+b.qy*a.vy+a.qz*b.vz+b.qz*a.vz
def path(a b:Plane ℝ)(s:ℝ):Plane ℝ:=
  ⟨a.e+s*b.e,a.v+s*b.v,a.vy+s*b.vy,a.vz+s*b.vz,a.p+s*b.p,
   a.qy+s*b.qy,a.qz+s*b.qz,a.d+s*b.d,a.t+s*b.t⟩
theorem actual_norm(a:Plane ℝ): ∑i:Space,∑j:Space,(a.visc i j)^2=a.squareP := by
  simp [squareP,visc,Fin.sum_univ_three];ring
theorem actual_energy_derivative(w η τ:ℝ)(a b:Plane ℝ):
    HasDerivAt (fun s=>(path a b s).energy w η τ) (work w η τ a b) 0 := by
  have L(x y:ℝ):HasDerivAt (fun s:ℝ=>x+s*y) y 0:=by
    have h:=(hasDerivAt_const 0 x).add ((hasDerivAt_id (0:ℝ)).mul_const y)
    change HasDerivAt (fun s:ℝ=>x+s*y) _ 0 at h
    simpa only [zero_add,one_mul] using h
  have H := (((((L a.e b.e).pow 2).div_const (3*w)).add
     (((((L a.v b.v).pow 2).add ((L a.vy b.vy).pow 2)).add ((L a.vz b.vz).pow 2)).const_mul w)).add
     (((((L a.p b.p).pow 2).const_mul (3/2)).add
        ((((((L a.qy b.qy).pow 2).add ((L a.qz b.qz).pow 2)).add ((L a.d b.d).pow 2)).add
          ((L a.t b.t).pow 2)).const_mul 2)).const_mul (τ/(2*η)))).div_const 2
  change HasDerivAt (fun s=>(path a b s).energy w η τ) _ 0 at H
  convert H using 1
  simp [work];ring

theorem actual_flux_derivative(a b:Plane ℝ):
    HasDerivAt (fun s=>(path a b s).flux) (fluxWork a b) 0 := by
  have L(x y:ℝ):HasDerivAt (fun s:ℝ=>x+s*y) y 0:=by
    have h:=(hasDerivAt_const 0 x).add ((hasDerivAt_id (0:ℝ)).mul_const y)
    change HasDerivAt (fun s:ℝ=>x+s*y) _ 0 at h
    simpa only [zero_add,one_mul] using h
  have H:=((((L a.e b.e).mul (L a.v b.v)).div_const 3).add
    ((L a.p b.p).mul (L a.v b.v))).add (((L a.qy b.qy).mul (L a.vy b.vy)).add ((L a.qz b.qz).mul (L a.vz b.vz)))
  convert H using 1
  · ext s;simp [path,flux,Pi.add_apply];ring
  · simp [fluxWork];ring

theorem actual_energy_balance {w η τ:ℝ}(hw:w≠0)(hη:η≠0)(a pt px:Plane ℝ)
    (h:blockRows w η τ a pt px):
    work w η τ a pt+fluxWork a px= -a.squareP/(2*η) :=by
  rcases h with ⟨E,V,P,Y,Q,Z,R,D,T⟩
  have H:work w η τ a pt+fluxWork a px+a.squareP/(2*η)=
    a.e/(3*w)*(pt.e+w*px.v)+a.v*(w*pt.v+px.e/3+px.p)+
    3*a.p/(4*η)*(τ*pt.p+a.p+4*η*px.v/3)+
    a.vy*(w*pt.vy+px.qy)+(a.qy/η)*(τ*pt.qy+a.qy+η*px.vy)+
    a.vz*(w*pt.vz+px.qz)+(a.qz/η)*(τ*pt.qz+a.qz+η*px.vz)+
    a.d/η*(τ*pt.d+a.d)+a.t/η*(τ*pt.t+a.t):=by
    unfold work fluxWork squareP
    field_simp [hw,hη]
    ring
  rw [E,V,P,Y,Q,Z,R,D,T] at H
  simp at H
  rw [neg_div]
  exact eq_neg_of_add_eq_zero_left H
theorem energy_nonnegative {w η τ:ℝ}(hw:0<w)(hη:0<η)(hτ:0<τ)(a:Plane ℝ):0≤a.energy w η τ :=by
  unfold energy squareP
  positivity

#print axioms actual_norm
#print axioms actual_energy_derivative
#print axioms actual_flux_derivative
#print axioms actual_energy_balance
end AdS5CFT4.Gauge.RelaxedHydro.Plane
