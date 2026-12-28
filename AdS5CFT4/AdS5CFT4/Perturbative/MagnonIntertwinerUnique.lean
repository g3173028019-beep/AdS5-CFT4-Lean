import AdS5CFT4.Perturbative.MagnonIntertwinerSolution
/-! # Generic uniqueness of the ten-channel intertwiner.
The two symmetric scalar states fix one normalization. The two 2×2
determinants T and W then determine the remaining independent channels
from the actual Q,S conditions, not via a prescribed S-matrix formula.
At exceptional momenta the theorem makes no rank assertion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
set_option backward.isDefEq.respectTransparency false
theorem normalized_unique (r s:Channels) (g u v c1 c2:ℂ)
    (U:u≠0) (V:v≠0) (T0:T u c1 c2≠0) (W0:W g v c1 c2≠0)
    (Q:QConditions r u v (bpar g u) (bpar g v))
    (Q':QConditions s u v (bpar g u) (bpar g v))
    (S:SConditions r u v c1 (dpar g u c1) c2 (dpar g v c2))
    (S':SConditions s u v c1 (dpar g u c1) c2 (dpar g v c2))
    (N:r.a+r.b=s.a+s.b):r=s:=by
  have E1:v*T u c1 c2*(r.g-s.g)=0:=by
    unfold T
    linear_combination (u*v*c1)*(Q.c2-Q'.c2)-(S.e11-S'.e11)+c1*u*(v^2-1)*N
  have EG:r.g=s.g:=sub_eq_zero.mp ((mul_eq_zero.mp E1).resolve_left (mul_ne_zero V T0))
  have E2:v*T u c1 c2*(r.h-s.h)=0:=by
    unfold T
    linear_combination (u*v*c1)*(Q.c12-Q'.c12)-(S.e19-S'.e19)+(c1-c2)*u*v*N
  have EH:r.h=s.h:=sub_eq_zero.mp ((mul_eq_zero.mp E2).resolve_left (mul_ne_zero V T0))
  have EK:r.k=s.k:=by linear_combination Q.c2-Q'.c2+v*N-u*EG
  have EL:r.l=s.l:=by linear_combination Q.c12-Q'.c12+N-u*EH
  have E3:u*W g v c1 c2*(r.a-s.a)=0:=by
    unfold W
    linear_combination -(dpar g v c2*u*v)*(Q.c8-Q'.c8)+bpar g v*(S.e5-S'.e5)+
      (dpar g v c2*u^2*v-bpar g v*c2*v)*EG
  have EA:r.a=s.a:=sub_eq_zero.mp ((mul_eq_zero.mp E3).resolve_left (mul_ne_zero U W0))
  have E4:u*W g v c1 c2*(r.c-s.c)=0:=by
    unfold W
    linear_combination c1*u*(Q.c8-Q'.c8)-v*(S.e5-S'.e5)-(c1*u^2-c2*v^2)*EG
  have EC:r.c=s.c:=sub_eq_zero.mp ((mul_eq_zero.mp E4).resolve_left (mul_ne_zero U W0))
  have EB:r.b=s.b:=by linear_combination N-EA
  have ED:r.d=s.d:=by linear_combination Q.c19-Q'.c19-bpar g v*u*EC+EG
  have EE:r.e=s.e:=by linear_combination Q.c22-Q'.c22+bpar g v*u*EC-v*EH
  have E5:v*(r.f-s.f)=0:=by linear_combination -(Q.c10-Q'.c10)+bpar g u*EG-bpar g v*ED
  have EF:r.f=s.f:=sub_eq_zero.mp ((mul_eq_zero.mp E5).resolve_left V)
  cases r;cases s;congr
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.normalized_unique
