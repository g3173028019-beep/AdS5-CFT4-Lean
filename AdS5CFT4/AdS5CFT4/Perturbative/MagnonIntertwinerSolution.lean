import AdS5CFT4.Perturbative.MagnonIntertwinerS
/-! # Explicit polynomial solution of all two-magnon residual odd constraints.
In the nonunitary gauge a₁=a₂=1, the representation parameters are b=g(1-U²),
d=1+bc and the central character K=cd=g(1-U⁻²). The same g is used for both
particles. The only residual polynomial arising in all channel constraints
is a linear combination of these two shortening/central equations.
The denominators are avoided by a common unnormalized coefficient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
set_option backward.isDefEq.respectTransparency false
def bpar (g u:ℂ):ℂ:=g*(1-u^2)
def dpar (g u c:ℂ):ℂ:=1+bpar g u*c
def T (u c1 c2:ℂ):ℂ:=u^2*c1-c2
def W (g v c1 c2:ℂ):ℂ:=v^2*dpar g v c2-bpar g v*c1
def normFactor (g u v c1 c2:ℂ):ℂ:=v*T u c1 c2*W g v c1 c2
def solution (g u v c1 c2:ℂ):Channels:=
  let ta:=T u c1 c2; let wa:=W g v c1 c2
  let b2:=bpar g v; let d2:=dpar g v c2
  let A:=c1*(v^2-1)*(u^2*d2-b2*c2)*v
  let C:=c1*(v^2-1)*(v^2*c2-u^2*c1)
  let G:=c1*u*(v^2-1)*wa
  let K:=(u^2*c1-c2*v^2)*wa
  let H:=u*(c1-c2)*v*wa
  let L:=c2*(u^2-1)*v*wa
  let D:=G-C*b2*u
  let E:=C*b2*u-H*v
  let F:= -c1*g*u*v*(v^2-1)*(g*(1-u^2)*(1-v^2)*(c1-c2)+u^2-v^2)
  ⟨A,normFactor g u v c1 c2-A,C,D,E,F,G,H,K,L⟩
def residual (g u v c1 c2:ℂ):ℂ:=(1-v^2)*(u^2*c1*dpar g u c1+bpar g u)-(1-u^2)*(v^2*c2*dpar g v c2+bpar g v)
theorem residual_zero (g u v c1 c2:ℂ)
    (A:u^2*c1*dpar g u c1+bpar g u=0)
    (B:v^2*c2*dpar g v c2+bpar g v=0):residual g u v c1 c2=0:=by simp [residual,A,B]
theorem solve_Q (g0 u v c1 c2:ℂ) (R:residual g0 u v c1 c2=0):QConditions (solution g0 u v c1 c2) u v (bpar g0 u) (bpar g0 v):=by
  simp only [residual,dpar,bpar] at R
  constructor
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (-g0*v^3 + g0*v)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (g0*v^3 - g0*v)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (v)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (-v)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (g0*u*v^3 - g0*u*v)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (-g0*u*v^3 + g0*u*v)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (-v^2)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (v^2)*R
theorem solve_S (g0 u v c1 c2:ℂ) (R:residual g0 u v c1 c2=0):SConditions (solution g0 u v c1 c2) u v c1 (dpar g0 u c1) c2 (dpar g0 v c2):=by
  simp only [residual,dpar,bpar] at R
  constructor
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (c1*g0*v^2 - c1*g0 - c2*g0*v^4 + c2*g0*v^2 + v^2)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (-c1*g0*u*v^2 + c1*g0*u + c2*g0*u*v^4 - c2*g0*u*v^2 - u*v^2)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (c1*g0*v^4 - c1*g0*v^2 - c2*g0*v^4 + c2*g0*v^2 + v^2)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (c2*g0*u*v^4 - c2*g0*u*v^2 - u*v^2)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (-c1*g0*v^3 + c1*g0*v + c2*g0*v^5 - c2*g0*v^3 - v^3)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (-c1*g0*v^3 + c1*g0*v + c2*g0*v^5 - c2*g0*v^3 - v^3)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (-c1*g0*v^4 + 2*c1*g0*v^2 - c1*g0)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (-c1*g0*u*v^2 + c1*g0*u)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (-c1*g0*v^2 + c1*g0 + c2*g0*v^4 - c2*g0*v^2 - v^2)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (c1*v^3 - c1*v)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (c1*u*v)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (-c1*u)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (c1*u)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (-c1*g0*u^2*v^2 + c1*g0*u^2)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (c1*g0*u^2*v^2 - c1*g0*u^2 - c1*g0*v^2 + c1*g0 + c2*g0*v^4 - c2*g0*v^2 - v^2)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (-c1*v^3 + c1*v)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    linear_combination (-c1*u*v)*R
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
  · dsimp [solution,normFactor,T,W,bpar,dpar]
    ring
theorem normalization (g u v c1 c2:ℂ):(solution g u v c1 c2).a+(solution g u v c1 c2).b=normFactor g u v c1 c2:=by simp [solution] <;>ring
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.solve_Q
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.solve_S
