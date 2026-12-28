import AdS5CFT4.Perturbative.GiantBoundaryBinaryRE

/-! Actual four-flavor tensor reflection identity on arbitrary
two-impurity amplitudes. Two independent binary reflection equations
act on different flavor coordinates. Their commutation is proved
on the genuine two-slot amplitude space rather than presumed from
a scalar factorization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantBoundary
open Complex
abbrev PairWave:=Flavor→Flavor→ℂ

def rL(h u:ℂ)(f:PairWave):PairWave:=fun a b=>h*f a b+u*f (b.1,a.2) (a.1,b.2)
def rR(h u:ℂ)(f:PairWave):PairWave:=fun a b=>h*f a b+u*f (a.1,b.2) (b.1,a.2)
def kL(c u:ℂ)(f:PairWave):PairWave:=fun a b=>dK c u a.1*f a b
def kR(c u:ℂ)(f:PairWave):PairWave:=fun a b=>dK c u a.2*f a b

theorem rr_rl(h x k y:ℂ)(f:PairWave):rR h x (rL k y f)=rL k y (rR h x f):=by
  funext a b
  simp [rR,rL]
  ring

theorem rr_kl(h x c y:ℂ)(f:PairWave):rR h x (kL c y f)=kL c y (rR h x f):=by
  funext a b
  simp [rR,kL]
  ring

theorem kr_rl(c x h y:ℂ)(f:PairWave):kR c x (rL h y f)=rL h y (kR c x f):=by
  funext a b
  simp [kR,rL]
  ring

theorem kr_kl(c x d y:ℂ)(f:PairWave):kR c x (kL d y f)=kL d y (kR c x f):=by
  funext a b
  simp [kR,kL]
  ring

theorem RE_left(h c u v:ℂ)(f:PairWave):
    rL h (u-v) (kL c u (rL h (u+v) (kL c v f)))=
      kL c v (rL h (u+v) (kL c u (rL h (u-v) f))):=by
  funext a b
  exact congrFun (binary_reflection h c u v (fun i=>f (i.1,a.2) (i.2,b.2))) (a.1,b.1)

theorem RE_right(h c u v:ℂ)(f:PairWave):
    rR h (u-v) (kR c u (rR h (u+v) (kR c v f)))=
      kR c v (rR h (u+v) (kR c u (rR h (u-v) f))):=by
  funext a b
  exact congrFun (binary_reflection h c u v (fun i=>f (a.1,i.1) (b.1,i.2))) (a.2,b.2)

def tensorR(h u:ℂ)(f:PairWave):PairWave:=rL h u (rR h u f)
def tensorK(c d u:ℂ)(f:PairWave):PairWave:=kL c u (kR d u f)

theorem four_flavor_reflection(h c d u v:ℂ)(f:PairWave):
    tensorR h (u-v) (tensorK c d u (tensorR h (u+v) (tensorK c d v f)))=
      tensorK c d v (tensorR h (u+v) (tensorK c d u (tensorR h (u-v) f))):=by
  unfold tensorR tensorK
  simp only [rr_rl,rr_kl,kr_rl,kr_kl,RE_left,RE_right]

#print axioms four_flavor_reflection
end AdS5CFT4.Perturbative.GiantBoundary
