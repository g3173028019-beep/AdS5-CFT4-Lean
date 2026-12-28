import AdS5CFT4.Perturbative.MagnonCrossedSinglet
/-! # Crossed singlet transport through a third actual two-body intertwiner.
The arbitrary third-site amplitude is kept; the constraints are the
literal finite components of the two adjacent swaps. The numerator
coefficient is read on a fixed FF singlet component, with no dressing
formula presumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
abbrev Triple:=Ix→Ix→Ix→ℂ
def scatter12 (r:Channels) (w:Triple) (x y z:Ix):ℂ:=scatter r (fun a b=>w a b z) x y
def scatter23 (r:Channels) (w:Triple) (x y z:Ix):ℂ:=scatter r (fun a b=>w x a b) y z
def etaTop (r s:Channels) (b u:ℂ):ℂ:=r.g*b*s.c+r.k*s.k*u
structure CrossConditions (r s:Channels) (b0 u:ℂ):Prop where
  h0: -b0^2*r.g*s.c + b0*r.a*s.b*u + b0*r.b*s.b*u - b0*r.k*s.k*u=0
  h1: b0^2*r.g*s.c + b0*r.a*s.a*u - b0*r.b*s.a*u - b0*r.b*s.b*u + b0*r.k*s.k*u - 2*r.f*s.l*u^2=0
  h2: -b0*r.a*s.a*u - b0*r.a*s.b*u + b0*r.b*s.a*u + 2*r.f*s.l*u^2=0
  h3: -b0*r.h*s.c*u - r.l*s.k*u^2=0
  h4: 2*b0*r.c*s.a*u + b0*r.c*s.b*u - r.d*s.l*u^2 + r.e*s.l*u^2=0
  h5: b0*r.a*s.g*u - b0*r.b*s.g*u - 2*r.f*s.d*u^2 - r.f*s.e*u^2=0
  h6: b0*r.g*s.h*u + r.k*s.f*u^2=0
  h7: -b0^2*r.g*s.c + b0*r.h*s.h*u - b0*r.k*s.k*u + r.l*s.f*u^2=0
  h8: b0*r.g*s.c*u - r.d*s.e*u^2 - r.e*s.e*u^2 + r.k*s.k*u^2=0
  h9: 2*b0*r.c*s.g*u - b0*r.g*s.c*u - r.d*s.d*u^2 + r.e*s.d*u^2 + r.e*s.e*u^2 - r.k*s.k*u^2=0
  h10: -2*b0*r.c*s.g*u + r.d*s.d*u^2 + r.d*s.e*u^2 - r.e*s.d*u^2=0
theorem literal_cross_pass (r s:Channels) (b0 u:ℂ) (J:CrossConditions r s b0 u)
    (f:Ix→ℂ) (x y z:Ix):
    u*scatter12 r (scatter23 s (fun a b k=>crossSinglet b0 u a b*f k)) x y z=
    etaTop r s b0 u*f x*crossSinglet b0 u y z:=by
  rcases x with ⟨xp,xi⟩;rcases y with ⟨yp,yi⟩;rcases z with ⟨zp,zi⟩
  cases xp <;>cases xi <;>cases yp <;>cases yi <;>cases zp <;>cases zi
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (false,false))*J.h0
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (false,false))*J.h1
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (false,true))*J.h2
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (true,false))*J.h5
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (true,true))*J.h5
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (true,false))*J.h6
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (true,true))*J.h6
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (false,false))*J.h2
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (false,true))*J.h1
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (true,false))*J.h5
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (true,true))*J.h5
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (false,true))*J.h0
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (true,false))*J.h6
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (true,true))*J.h6
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (true,false))*J.h7
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (false,false))*J.h3
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (true,false))*J.h7
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (false,true))*J.h3
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (true,false))*J.h8
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (false,false))*J.h4
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (false,true))*J.h4
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (true,false))*J.h9
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (true,true))*J.h10
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (true,true))*J.h7
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (false,false))*J.h3
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (true,true))*J.h7
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (false,true))*J.h3
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (false,false))*J.h4
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (false,true))*J.h4
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination (f (true,false))*J.h10
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (true,true))*J.h9
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> linear_combination -(f (true,true))*J.h8
  · simp [scatter12,scatter23,scatter,crossSinglet,etaTop,eps,sg,-mul_eq_zero] <;> ring
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.literal_cross_pass
