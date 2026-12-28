import AdS5CFT4.Perturbative.MagnonIntertwinerBraided
/-! # Reverse-order algebraic unitarity of the actual polynomial intertwiner.
The ten invariant channels close under literal two-body composition.
The two reversed solutions multiply to the product of their normalization
factors times the identity. This is braid inverse for the symmetry-fixed
matrix part; no physical Hermitian or analytic crossing property of an
unspecified scalar dressing factor is asserted. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
set_option backward.isDefEq.respectTransparency false
def compose (s r:Channels):Channels:=
  ⟨s.a*r.a+s.b*r.b+2*s.f*r.c,
    s.a*r.b+s.b*r.a-2*s.f*r.c,
    s.c*(r.a-r.b)+(s.d-s.e)*r.c,
    s.d*r.d+s.e*r.e+2*s.c*r.f,
    s.d*r.e+s.e*r.d-2*s.c*r.f,
    (s.a-s.b)*r.f+s.f*(r.d-r.e),
    s.g*r.g+s.k*r.h,
    s.h*r.g+s.l*r.h,
    s.g*r.k+s.k*r.l,
    s.h*r.k+s.l*r.l⟩
theorem literal_compose (s r:Channels) (w:Tensor):
    scatter s (scatter r w)=scatter (compose s r) w:=by
  funext x y;rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩
  cases p <;>cases i <;>cases q <;>cases j <;>simp [scatter,compose,eps,sg] <;>ring
def idChannel (z:ℂ):Channels:=⟨z,0,0,z,0,0,z,0,0,z⟩
theorem id_scatter (z:ℂ) (w:Tensor) (x y:Ix):scatter (idChannel z) w x y=z*w x y:=by
  rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩;cases p <;>cases q <;>simp [scatter,idChannel]
theorem channel_ext (r s:Channels)
    (ha:r.a=s.a) (hb:r.b=s.b) (hc:r.c=s.c) (hd:r.d=s.d) (he:r.e=s.e)
    (hf:r.f=s.f) (hg:r.g=s.g) (hh:r.h=s.h) (hk:r.k=s.k) (hl:r.l=s.l):r=s:=by
  cases r;cases s;congr
theorem reverse_solution (g u v c1 c2:ℂ) (R:residual g u v c1 c2=0):
    compose (solution g v u c2 c1) (solution g u v c1 c2)=
      idChannel (normFactor g v u c2 c1*normFactor g u v c1 c2):=by
  simp only [residual,dpar,bpar] at R
  apply channel_ext
  · dsimp [compose,idChannel,solution,normFactor,T,W,dpar,bpar]
    linear_combination (-u*v*(c1*u^2 - c2*v^2))*R
  · dsimp [compose,idChannel,solution,normFactor,T,W,dpar,bpar]
    linear_combination (u*v*(c1*u^2 - c2*v^2))*R
  · dsimp [compose,idChannel,solution,normFactor,T,W,dpar,bpar]
    linear_combination (-v*(c1*u^2 - c2)*(c1*u^2 - c2*v^2))*R
  · dsimp [compose,idChannel,solution,normFactor,T,W,dpar,bpar]
    linear_combination (-u*v*(c1^2*g*u^4*v^2 - c1^2*g*u^4 - c1^2*g*u^2*v^2 + c1^2*g*u^2 - c1*u^2*v^2 - c2^2*g*u^2*v^4 + c2^2*g*u^2*v^2 + c2^2*g*v^4 - c2^2*g*v^2 + c2*u^2*v^2))*R
  · dsimp [compose,idChannel,solution,normFactor,T,W,dpar,bpar]
    linear_combination (u*v*(c1^2*g*u^4*v^2 - c1^2*g*u^4 - c1^2*g*u^2*v^2 + c1^2*g*u^2 - c1*u^2*v^2 - c2^2*g*u^2*v^4 + c2^2*g*u^2*v^2 + c2^2*g*v^4 - c2^2*g*v^2 + c2*u^2*v^2))*R
  · dsimp [compose,idChannel,solution,normFactor,T,W,dpar,bpar]
    linear_combination (-g*u^2*v*(-c1 + c2*v^2)*(c1*g*u^2*v^2 - c1*g*u^2 - c1*g*v^2 + c1*g - c2*g*u^2*v^2 + c2*g*u^2 + c2*g*v^2 - c2*g + u^2 - v^2))*R
  · dsimp [compose,idChannel,solution,normFactor,T,W,dpar,bpar]
    ring
  · dsimp [compose,idChannel,solution,normFactor,T,W,dpar,bpar]
    ring
  · dsimp [compose,idChannel,solution,normFactor,T,W,dpar,bpar]
    ring
  · dsimp [compose,idChannel,solution,normFactor,T,W,dpar,bpar]
    ring
theorem reverse_scatter (g u v c1 c2:ℂ) (R:residual g u v c1 c2=0) (w:Tensor):
    scatter (solution g v u c2 c1) (scatter (solution g u v c1 c2) w)=
      fun x y=>normFactor g v u c2 c1*normFactor g u v c1 c2*w x y:=by
  rw [literal_compose,reverse_solution _ _ _ _ _ R]
  funext x y;exact id_scatter _ _ _ _
def normScatter (g u v c1 c2:ℂ):Tensor→Tensor:=
  scaledScatter (solution g u v c1 c2) (normFactor g u v c1 c2)⁻¹
theorem reverse_normalized (g u v c1 c2:ℂ)
    (A:normFactor g u v c1 c2≠0) (B:normFactor g v u c2 c1≠0)
    (R:residual g u v c1 c2=0) (w:Tensor):
    normScatter g v u c2 c1 (normScatter g u v c1 c2 w)=w:=by
  funext x y
  unfold normScatter scaledScatter
  rw [scatter_scalar]
  have H:=congrFun (congrFun (reverse_scatter g u v c1 c2 R w) x) y
  rw [H];field_simp [A,B] <;>ring
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.reverse_solution
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.reverse_normalized
