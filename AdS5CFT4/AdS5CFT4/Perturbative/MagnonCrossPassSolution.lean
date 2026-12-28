import AdS5CFT4.Perturbative.MagnonCrossPassChannels
import AdS5CFT4.Perturbative.MagnonIntertwinerReverse
/-! # Exact crossed-singlet polynomial certificate.
The second solution, at U⁻¹ and the crossed coefficient, is multiplied
by U² b₁² to avoid all inverse powers. For every component of the
third excitation passing the singlet the residual is a polynomial
multiple of the same original two-particle short-shell relation.
The scalar coefficient is therefore actually read from the matrices. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
set_option backward.isDefEq.respectTransparency false
def crossScale (g u:ℂ):ℂ:=u^2*(bpar g u)^2
def crossScaled (g u v c1 c2:ℂ):Channels:=
  let b:=bpar g u; let d:=dpar g u c1
  let b2:=bpar g v; let d2:=dpar g v c2
  let tn:=d-b*c2; let wn:=v^2*d2*b-b2*u^2*d
  let A:=u^2*b*d*(v^2-1)*(d2-u^2*b2*c2)*v
  let C:=u^4*d*(v^2-1)*(v^2*c2*b-d)
  let G:=u^3*d*(v^2-1)*wn
  let K:=u^2*(d-b*c2*v^2)*wn
  let H:=u*(u^2*d-b*c2)*v*wn
  let L:=b*c2*(1-u^2)*v*wn
  let D:=G-u^3*d*(v^2-1)*(v^2*c2*b-d)*b2
  let E:=u^3*d*(v^2-1)*(v^2*c2*b-d)*b2-H*v
  let F:= -u*d*g*v*(v^2-1)*(g*(u^2-1)*(1-v^2)*(u^2*d-b*c2)+b*(1-u^2*v^2))
  ⟨A,u^2*v*tn*wn-A,C,D,E,F,G,H,K,L⟩
def scaleChannels (z:ℂ) (r:Channels):Channels:=⟨z*r.a,z*r.b,z*r.c,z*r.d,z*r.e,z*r.f,z*r.g,z*r.h,z*r.k,z*r.l⟩
theorem scaled_channel_matrix (z:ℂ) (r:Channels) (w:Tensor) (x y:Ix):
    scatter (scaleChannels z r) w x y=z*scatter r w x y:=by
  rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩
  cases p <;>cases q <;>simp [scatter,scaleChannels] <;>ring
theorem actual_crossScaled (g u v c1 c2:ℂ) (U:u≠0) (B:bpar g u≠0):
    crossScaled g u v c1 c2=scaleChannels (crossScale g u) (solution g u⁻¹ v (crossC g u c1) c2):=by
  apply channel_ext <;>dsimp [crossScaled,scaleChannels,crossScale,solution,crossC,normFactor,T,W] <;>field_simp [U,B] <;>ring
theorem cross_conditions (g0 u v c1 c2:ℂ) (H:residual g0 u v c1 c2=0):
    CrossConditions (solution g0 u v c1 c2) (crossScaled g0 u v c1 c2) (bpar g0 u) u:=by
  simp only [residual,dpar,bpar] at H
  constructor
  · dsimp [solution,crossScaled,normFactor,T,W,bpar,dpar]
    linear_combination (-g0^2*u^3*(u - 1)*(u + 1)*(v - 1)*(v + 1)*(-c1*g0*u^2 + c1*g0 + c2*g0*u^2*v^2 - c2*g0*v^2 + 1)*(-c1*g0*v^2 + c1*g0 + c2*g0*v^4 - c2*g0*v^2 - v^2))*H
  · dsimp [solution,crossScaled,normFactor,T,W,bpar,dpar]
    linear_combination (-g0^3*u^3*(u - 1)*(u + 1)*(v - 1)*(v + 1)*(-c1^2*g0*u^2*v^2 + c1^2*g0*u^2 + c1^2*g0*v^2 - c1^2*g0 + 2*c1*c2*g0*u^2*v^4 - 2*c1*c2*g0*u^2*v^2 - 2*c1*c2*g0*v^4 + 2*c1*c2*g0*v^2 + c1*u^4*v^2 - 3*c1*u^2*v^2 + 3*c1*v^2 - c1 - c2^2*g0*u^2*v^6 + c2^2*g0*u^2*v^4 + c2^2*g0*v^6 - c2^2*g0*v^4 + c2*u^2*v^2 - c2*v^4))*H
  · dsimp [solution,crossScaled,normFactor,T,W,bpar,dpar]
    linear_combination (g0^2*u^3*v^2*(u - 1)*(u + 1)*(v - 1)*(v + 1)*(c1*g0*u^4 - 2*c1*g0*u^2 + c1*g0 - c2*g0*u^2*v^2 + c2*g0*u^2 + c2*g0*v^2 - c2*g0 - 1))*H
  · dsimp [solution,crossScaled,normFactor,T,W,bpar,dpar]
    linear_combination (-g0*u^4*v*(u - 1)*(u + 1)*(-c1*g0*u^2 + c1*g0 + c2*g0*u^2*v^2 - c2*g0*v^2 + 1)*(-c1*g0*v^2 + c1*g0 + c2*g0*v^4 - c2*g0*v^2 - v^2))*H
  · dsimp [solution,crossScaled,normFactor,T,W,bpar,dpar]
    linear_combination (-g0^2*u^3*v*(u - 1)*(u + 1)*(-c1^2*g0*u^4*v^2 + c1^2*g0*u^4 + c1^2*g0*u^2*v^2 - c1^2*g0*u^2 + c1*c2*g0*u^4*v^4 - c1*c2*g0*u^4*v^2 - c1*c2*g0*v^4 + c1*c2*g0*v^2 - c1*u^2*v^2 + 2*c1*v^2 - c1 - c2^2*g0*u^2*v^6 + c2^2*g0*u^2*v^4 + c2^2*g0*v^6 - c2^2*g0*v^4 + c2*u^2*v^2 - c2*v^4))*H
  · dsimp [solution,crossScaled,normFactor,T,W,bpar,dpar]
    linear_combination (g0^2*u^4*v*(v - 1)*(v + 1)*(c1^2*g0^2*u^6*v^4 - 2*c1^2*g0^2*u^6*v^2 + c1^2*g0^2*u^6 - 3*c1^2*g0^2*u^4*v^4 + 6*c1^2*g0^2*u^4*v^2 - 3*c1^2*g0^2*u^4 + 3*c1^2*g0^2*u^2*v^4 - 6*c1^2*g0^2*u^2*v^2 + 3*c1^2*g0^2*u^2 - c1^2*g0^2*v^4 + 2*c1^2*g0^2*v^2 - c1^2*g0^2 - c1*g0*u^4*v^4 + 3*c1*g0*u^4*v^2 - 2*c1*g0*u^4 + 2*c1*g0*u^2*v^4 - 5*c1*g0*u^2*v^2 + 3*c1*g0*u^2 - c1*g0*v^4 + 2*c1*g0*v^2 - c1*g0 - c2*g0*u^2*v^4 + c2*g0*u^2*v^2 + c2*g0*v^4 - c2*g0*v^2 + u^2 - v^2))*H
  · dsimp [solution,crossScaled,normFactor,T,W,bpar,dpar]
    linear_combination (-g0^2*u^3*v*(u - 1)*(u + 1)*(v - 1)*(v + 1)*(-c1*g0*v^2 + c1*g0 + c2*g0*v^4 - c2*g0*v^2 - v^2))*H
  · dsimp [solution,crossScaled,normFactor,T,W,bpar,dpar]
    linear_combination (-g0^2*u^3*(u - 1)*(u + 1)*(-c1*g0*v^2 + c1*g0 + c2*g0*v^4 - c2*g0*v^2 - v^2)*(-c1*g0*u^2*v^2 + c1*g0*u^2 + c1*g0*v^2 - c1*g0 + c2*g0*u^2*v^4 - c2*g0*u^2*v^2 - c2*g0*v^4 + c2*g0*v^2 - u^2*v^2 + 2*v^2 - 1))*H
  · dsimp [solution,crossScaled,normFactor,T,W,bpar,dpar]
    linear_combination (g0*u^4*v^2*(u - 1)*(u + 1)*(-c1*g0*v^2 + c1*g0 + c2*g0*v^4 - c2*g0*v^2 - v^2))*H
  · dsimp [solution,crossScaled,normFactor,T,W,bpar,dpar]
    linear_combination (g0*u^4*v^2*(c1^2*g0^2*u^6*v^4 - 2*c1^2*g0^2*u^6*v^2 + c1^2*g0^2*u^6 - 3*c1^2*g0^2*u^4*v^4 + 6*c1^2*g0^2*u^4*v^2 - 3*c1^2*g0^2*u^4 + 3*c1^2*g0^2*u^2*v^4 - 6*c1^2*g0^2*u^2*v^2 + 3*c1^2*g0^2*u^2 - c1^2*g0^2*v^4 + 2*c1^2*g0^2*v^2 - c1^2*g0^2 - c1*g0*u^4*v^4 + 3*c1*g0*u^4*v^2 - 2*c1*g0*u^4 + 2*c1*g0*u^2*v^4 - 5*c1*g0*u^2*v^2 + 3*c1*g0*u^2 - c1*g0*v^4 + 2*c1*g0*v^2 - c1*g0 - c2*g0*u^2*v^4 + c2*g0*u^2*v^2 + c2*g0*v^4 - c2*g0*v^2 + u^2 - v^2))*H
  · dsimp [solution,crossScaled,normFactor,T,W,bpar,dpar]
    linear_combination (-g0*u^4*v^2*(v - 1)*(v + 1)*(c1^2*g0^2*u^6*v^2 - c1^2*g0^2*u^6 - 3*c1^2*g0^2*u^4*v^2 + 3*c1^2*g0^2*u^4 + 3*c1^2*g0^2*u^2*v^2 - 3*c1^2*g0^2*u^2 - c1^2*g0^2*v^2 + c1^2*g0^2 - c1*g0*u^4*v^2 + 2*c1*g0*u^4 + 2*c1*g0*u^2*v^2 - 4*c1*g0*u^2 - c1*g0*v^2 + 2*c1*g0 - u^2))*H
theorem actual_cross_pass (g u v c1 c2:ℂ) (H:residual g u v c1 c2=0)
    (f:Ix→ℂ) (x y z:Ix):
    u*scatter12 (solution g u v c1 c2) (scatter23 (crossScaled g u v c1 c2)
      (fun a b k=>crossSinglet (bpar g u) u a b*f k)) x y z=
    etaTop (solution g u v c1 c2) (crossScaled g u v c1 c2) (bpar g u) u*f x*crossSinglet (bpar g u) u y z:=
  literal_cross_pass _ _ _ _ (cross_conditions _ _ _ _ _ H) _ _ _ _
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.actual_crossScaled
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.actual_cross_pass
