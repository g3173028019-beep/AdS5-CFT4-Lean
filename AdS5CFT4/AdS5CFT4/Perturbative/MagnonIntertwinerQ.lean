import AdS5CFT4.Perturbative.MagnonBraiding
/-! # Actual two-excitation swap on the short 2|2 residual modules.
The ten tensor channels are invariant contractions of the two ordinary
doublets and their epsilon singlets. This module proves their complete
finite linear intertwining check on every amplitude, in a gauge a₁=a₂=1.
The parameter solution and scalar factor are deliberately separate. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
structure Channels where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ
  f : ℂ
  g : ℂ
  h : ℂ
  k : ℂ
  l : ℂ
def scatter (r:Channels) (w:Tensor) (x y:Ix):ℂ:=
  if x.1 then
    if y.1 then r.d*w x y+r.e*w y x+r.c*eps x.2 y.2*(w (false,false) (false,true)-w (false,true) (false,false))
    else r.h*w (false,y.2) (true,x.2)+r.l*w x y
  else
    if y.1 then r.g*w x y+r.k*w (true,y.2) (false,x.2)
    else r.a*w x y+r.b*w y x+r.f*eps x.2 y.2*(w (true,false) (true,true)-w (true,true) (true,false))
def oddAction (a b:ℂ) (L R:OddMap) (w:Tensor) (x y:Ix):ℂ:=
  a*L.coef x*w (L.src x) y+b*sg x.1*R.coef y*w x (R.src y)
structure QConditions (r:Channels) (u v b1 b2:ℂ):Prop where
  c0: -b1*r.g*v + b2*r.a*u + r.f=0
  c1: b1*r.b - b1*r.k*v + r.f*u=0
  c2: -r.a*v - r.b*v + r.g*u + r.k=0
  c3: b2*r.b*u - b2*r.h - r.f=0
  c4: b1*r.a - b2*r.l - r.f*u=0
  c5: -b1*r.g*v + b2*r.a*u + b2*r.b*u - b2*r.h=0
  c6: b1*r.a + b1*r.b - b1*r.k*v - b2*r.l=0
  c7: b2*r.c - r.b*v + r.k=0
  c8: -b2*r.c - r.a*v + r.g*u=0
  c9: -b2*r.e - b2*r.k*u + r.f*v=0
  c10: b1*r.g - b2*r.d - r.f*v=0
  c11: b1*r.g - b2*r.d - b2*r.e - b2*r.k*u=0
  c12: -r.a - r.b + r.h*u + r.l=0
  c13: b1*r.c*v - r.a + r.l=0
  c14: -b1*r.c*v - r.b + r.h*u=0
  c15: b1*r.d*v - b2*r.l*u - r.f=0
  c16: b1*r.e*v + b1*r.h + r.f=0
  c17: r.d + r.e - r.g + r.h*v=0
  c18: -r.d*u - r.e*u - r.k + r.l*v=0
  c19: b2*r.c*u + r.d - r.g=0
  c20: -b1*r.c - r.e*u - r.k=0
  c21: b1*r.d*v + b1*r.e*v + b1*r.h - b2*r.l*u=0
  c22: -b2*r.c*u + r.e + r.h*v=0
  c23: b1*r.c - r.d*u + r.l*v=0
theorem actual_Q (r:Channels) (u v b1 b2:ℂ) (J:QConditions r u v b1 b2)
    (i j:Bool) (w:Tensor) (x y:Ix):
    scatter r (oddAction 1 u (qmap 1 b1 i j) (qmap 1 b2 i j) w) x y=
    oddAction 1 v (qmap 1 b2 i j) (qmap 1 b1 i j) (scatter r w) x y:=by
  rcases x with ⟨xp,xi⟩;rcases y with ⟨yp,yi⟩
  cases i <;>cases j <;>cases xp <;>cases xi <;>cases yp <;>cases yi
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (true,true))*J.c0 +(w (true,true) (false,false))*J.c1
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (false,false))*J.c2
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (true,true))*J.c3 +(w (true,true) (false,false))*J.c4
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,true) (true,true))*J.c5 +(w (true,true) (false,true))*J.c6
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (false,true))*J.c7 +(w (false,true) (false,false))*J.c8 +(w (true,false) (true,true))*J.c9 +(w (true,true) (true,false))*J.c10
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (true,true) (true,true))*J.c11
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (false,false))*J.c12
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (false,true))*J.c13 +(w (false,true) (false,false))*J.c14 +(w (true,false) (true,true))*J.c15 +(w (true,true) (true,false))*J.c16
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (true,false))*J.c17 +(w (true,false) (false,false))*J.c18
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (true,true))*J.c19 +(w (true,true) (false,false))*J.c20
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (true,true) (true,true))*J.c21
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (true,true))*J.c22 +(w (true,true) (false,false))*J.c23
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination -(w (false,false) (true,true))*J.c5 -(w (true,true) (false,false))*J.c6
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination -(w (false,true) (true,true))*J.c3 -(w (true,true) (false,true))*J.c4
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (false,true))*J.c8 +(w (false,true) (false,false))*J.c7 -(w (true,false) (true,true))*J.c9 -(w (true,true) (true,false))*J.c10
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination -(w (true,true) (true,true))*J.c11
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination -(w (false,true) (true,true))*J.c0 -(w (true,true) (false,true))*J.c1
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,true) (false,true))*J.c2
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (false,true))*J.c14 +(w (false,true) (false,false))*J.c13 -(w (true,false) (true,true))*J.c15 -(w (true,true) (true,false))*J.c16
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,true) (false,true))*J.c12
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,true) (true,false))*J.c17 +(w (true,false) (false,true))*J.c18
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,true) (true,true))*J.c19 +(w (true,true) (false,true))*J.c20
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination -(w (true,true) (true,true))*J.c21
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,true) (true,true))*J.c22 +(w (true,true) (false,true))*J.c23
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination -(w (false,false) (true,false))*J.c0 -(w (true,false) (false,false))*J.c1
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (false,false))*J.c2
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination -(w (false,false) (true,false))*J.c3 -(w (true,false) (false,false))*J.c4
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination -(w (false,true) (true,false))*J.c5 -(w (true,false) (false,true))*J.c6
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination -(w (true,false) (true,false))*J.c11
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (false,true))*J.c7 +(w (false,true) (false,false))*J.c8 -(w (true,false) (true,true))*J.c10 -(w (true,true) (true,false))*J.c9
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination -(w (true,false) (true,false))*J.c21
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (true,false))*J.c22 +(w (true,false) (false,false))*J.c23
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (false,false))*J.c12
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (false,true))*J.c13 +(w (false,true) (false,false))*J.c14 -(w (true,false) (true,true))*J.c16 -(w (true,true) (true,false))*J.c15
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (true,false))*J.c19 +(w (true,false) (false,false))*J.c20
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (true,true))*J.c17 +(w (true,true) (false,false))*J.c18
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (true,false))*J.c5 +(w (true,false) (false,false))*J.c6
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,true) (true,false))*J.c3 +(w (true,false) (false,true))*J.c4
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (true,false) (true,false))*J.c11
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (false,true))*J.c8 +(w (false,true) (false,false))*J.c7 +(w (true,false) (true,true))*J.c10 +(w (true,true) (true,false))*J.c9
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,true) (true,false))*J.c0 +(w (true,false) (false,true))*J.c1
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,true) (false,true))*J.c2
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (true,false) (true,false))*J.c21
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> ring
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,true) (true,false))*J.c22 +(w (true,false) (false,true))*J.c23
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,false) (false,true))*J.c14 +(w (false,true) (false,false))*J.c13 +(w (true,false) (true,true))*J.c16 +(w (true,true) (true,false))*J.c15
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,true) (false,true))*J.c12
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,true) (true,false))*J.c19 +(w (true,false) (false,true))*J.c20
  · simp [scatter,oddAction,qmap,δ,eps,sg] <;> linear_combination (w (false,true) (true,true))*J.c17 +(w (true,true) (false,true))*J.c18
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.actual_Q
