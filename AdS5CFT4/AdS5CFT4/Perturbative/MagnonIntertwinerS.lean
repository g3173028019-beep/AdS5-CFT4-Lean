import AdS5CFT4.Perturbative.MagnonIntertwinerQ
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
structure SConditions (r:Channels) (u v c1 d1 c2 d2:ℂ):Prop where
  e0: -d1*r.g*u + d2*r.a*v + d2*r.b*v - d2*r.h*u*v=0
  e1: d1*r.a*u*v + d1*r.b*u*v - d1*r.k*u - d2*r.l*u*v=0
  e2: -c1*r.f*u*v + d2*r.b*v - d2*r.h*u*v=0
  e3: -c2*r.f*v + d1*r.a*u*v - d2*r.l*u*v=0
  e4: d1*r.g*u*v - d2*r.d*u*v - d2*r.e*u*v - d2*r.k*v=0
  e5: -c1*r.a*u + c2*r.g*v - d2*r.c*u*v=0
  e6: -c1*r.b*u + c1*r.k*u*v + d2*r.c*u*v=0
  e7: -c1*r.f*u + d1*r.g*u*v - d2*r.d*u*v=0
  e8: c1*r.f*u - d2*r.e*u*v - d2*r.k*v=0
  e9: c1*r.f*u*v - d1*r.g*u + d2*r.a*v=0
  e10: c2*r.f*v + d1*r.b*u*v - d1*r.k*u=0
  e11: -c1*r.a*u - c1*r.b*u + c1*r.k*u*v + c2*r.g*v=0
  e12: d1*r.d*u + d1*r.e*u + d1*r.h*u*v - d2*r.l*v=0
  e13: c1*r.e*u*v + c1*r.h*u - d2*r.c*v=0
  e14: c1*r.l*u - c2*r.d*v + d1*r.c*u*v=0
  e15: -c2*r.b*u*v + c2*r.h*v - d1*r.c*u=0
  e16: c1*r.l*u*v - c2*r.a*u*v + d1*r.c*u=0
  e17: c2*r.f*u*v + d1*r.e*u + d1*r.h*u*v=0
  e18: -c2*r.f*u*v + d1*r.d*u - d2*r.l*v=0
  e19: c1*r.l*u*v - c2*r.a*u*v - c2*r.b*u*v + c2*r.h*v=0
  e20: c1*r.d*u*v - c2*r.g*u*v + d2*r.c*v=0
  e21: -c2*r.e*v - c2*r.k*u*v - d1*r.c*u*v=0
  e22: c1*r.d*u*v + c1*r.e*u*v + c1*r.h*u - c2*r.g*u*v=0
  e23: c1*r.l*u - c2*r.d*v - c2*r.e*v - c2*r.k*u*v=0
theorem actual_scaled_S (r:Channels) (u v c1 d1 c2 d2:ℂ) (J:SConditions r u v c1 d1 c2 d2)
    (i j:Bool) (w:Tensor) (x y:Ix):
    scatter r (oddAction (u*v) v (smap c1 d1 j i) (smap c2 d2 j i) w) x y=
    oddAction (u*v) u (smap c2 d2 j i) (smap c1 d1 j i) (scatter r w) x y:=by
  rcases x with ⟨xp,xi⟩;rcases y with ⟨yp,yi⟩
  cases i <;>cases j <;>cases xp <;>cases xi <;>cases yp <;>cases yi
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (true,false))*J.e0 +(w (true,false) (false,false))*J.e1
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,true) (true,false))*J.e2 +(w (true,false) (false,true))*J.e3
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (true,false) (true,false))*J.e4
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (false,true))*J.e5 +(w (false,true) (false,false))*J.e6 +(w (true,false) (true,true))*J.e7 +(w (true,true) (true,false))*J.e8
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,true) (true,false))*J.e9 +(w (true,false) (false,true))*J.e10
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,true) (false,true))*J.e11
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (true,false) (true,false))*J.e12
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,true) (true,false))*J.e13 +(w (true,false) (false,true))*J.e14
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (false,true))*J.e15 +(w (false,true) (false,false))*J.e16 +(w (true,false) (true,true))*J.e17 +(w (true,true) (true,false))*J.e18
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,true) (false,true))*J.e19
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,true) (true,false))*J.e20 +(w (true,false) (false,true))*J.e21
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,true) (true,true))*J.e22 +(w (true,true) (false,true))*J.e23
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (true,false))*J.e9 +(w (true,false) (false,false))*J.e10
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination -(w (false,false) (false,false))*J.e11
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (true,false))*J.e2 +(w (true,false) (false,false))*J.e3
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,true) (true,false))*J.e0 +(w (true,false) (false,true))*J.e1
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (true,false) (true,false))*J.e4
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination -(w (false,false) (false,true))*J.e6 -(w (false,true) (false,false))*J.e5 +(w (true,false) (true,true))*J.e7 +(w (true,true) (true,false))*J.e8
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (true,false) (true,false))*J.e12
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination -(w (false,false) (true,false))*J.e13 -(w (true,false) (false,false))*J.e14
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination -(w (false,false) (false,false))*J.e19
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination -(w (false,false) (false,true))*J.e16 -(w (false,true) (false,false))*J.e15 +(w (true,false) (true,true))*J.e17 +(w (true,true) (true,false))*J.e18
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination -(w (false,false) (true,false))*J.e20 -(w (true,false) (false,false))*J.e21
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination -(w (false,false) (true,true))*J.e22 -(w (true,true) (false,false))*J.e23
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (true,true))*J.e0 +(w (true,true) (false,false))*J.e1
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,true) (true,true))*J.e2 +(w (true,true) (false,true))*J.e3
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination -(w (false,false) (false,true))*J.e5 -(w (false,true) (false,false))*J.e6 +(w (true,false) (true,true))*J.e8 +(w (true,true) (true,false))*J.e7
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (true,true) (true,true))*J.e4
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,true) (true,true))*J.e9 +(w (true,true) (false,true))*J.e10
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination -(w (false,true) (false,true))*J.e11
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination -(w (false,false) (false,true))*J.e15 -(w (false,true) (false,false))*J.e16 +(w (true,false) (true,true))*J.e18 +(w (true,true) (true,false))*J.e17
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination -(w (false,true) (false,true))*J.e19
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination -(w (false,true) (true,false))*J.e22 -(w (true,false) (false,true))*J.e23
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination -(w (false,true) (true,true))*J.e20 -(w (true,true) (false,true))*J.e21
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (true,true) (true,true))*J.e12
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination -(w (false,true) (true,true))*J.e13 -(w (true,true) (false,true))*J.e14
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (true,true))*J.e9 +(w (true,true) (false,false))*J.e10
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (false,false))*J.e11
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (true,true))*J.e2 +(w (true,true) (false,false))*J.e3
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,true) (true,true))*J.e0 +(w (true,true) (false,true))*J.e1
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (false,true))*J.e6 +(w (false,true) (false,false))*J.e5 +(w (true,false) (true,true))*J.e8 +(w (true,true) (true,false))*J.e7
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (true,true) (true,true))*J.e4
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (false,false))*J.e19
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (false,true))*J.e16 +(w (false,true) (false,false))*J.e15 +(w (true,false) (true,true))*J.e18 +(w (true,true) (true,false))*J.e17
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (true,false))*J.e22 +(w (true,false) (false,false))*J.e23
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (true,true))*J.e20 +(w (true,true) (false,false))*J.e21
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (true,true) (true,true))*J.e12
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> linear_combination (w (false,false) (true,true))*J.e13 +(w (true,true) (false,false))*J.e14
  · simp [scatter,oddAction,smap,δ,eps,sg] <;> ring
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.actual_scaled_S
