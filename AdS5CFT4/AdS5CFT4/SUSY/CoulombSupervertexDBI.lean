import AdS5CFT4.SUSY.CoulombSupervertexComponent
import AdS5CFT4.Moduli.D3EuclideanFlux
/-! Independent physical polarized quartic action read.
Complexify the verified Euclidean D3 constant-field invariant,
using an explicit Weyl frame for its selfdual and anti-selfdual
two-form components. Each rank-one on-shell Weyl field is null,
and the two opposite-helicity pairs give the exact local
F⁴ four-gluon spinor numerator. External field normalization is
the chosen Weyl rank-one field strength; no implicit LSZ factor. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.Coulomb
open BigOperators AdS5CFT4.Moduli.Probe4
abbrev CFlux:=Fin 6→ℂ
def fluxScalar(f:CFlux):ℂ:=∑k:Fin 6,(f k)^2
def fluxPf(f:CFlux):ℂ:=f 0*f 5-f 1*f 4+f 2*f 3
def complexInvariant(f:CFlux):ℂ:=(fluxScalar f)^2-4*(fluxPf f)^2
def realComplexFlux(f:F2):CFlux:=![f.f01,f.f02,f.f03,f.f12,f.f13,f.f23]
theorem real_DBI_invariant(f:F2):
 complexInvariant (realComplexFlux f)=(invariant f:ℂ):=by
 rw [(invariant_squares f).1]
 unfold complexInvariant fluxScalar fluxPf realComplexFlux F2.scalar F2.pf
 simp [Fin.sum_univ_succ]
 push_cast
 ring

def norm3(X:Fin 3→ℂ):ℂ:=∑i:Fin 3,(X i)^2
def composeChiral(A B:Fin 3→ℂ):CFlux:=
 ![A 0+B 0,A 1+B 1,A 2+B 2,A 2-B 2,-A 1+B 1,A 0-B 0]
theorem chiral_invariant(A B:Fin 3→ℂ):
 complexInvariant (composeChiral A B)=16*norm3 A*norm3 B:=by
 unfold complexInvariant fluxScalar fluxPf composeChiral norm3
 simp [Fin.sum_univ_succ]
 ring

def polarization(u:Spinors)(a b:Fin 4)(x y:ℂ)(i j:Fin 2):ℂ:=
 x*u a i*u a j+y*u b i*u b j
def chiralFromWeyl(u:Spinors)(a b:Fin 4)(x y:ℂ):Fin 3→ℂ:=
 let D:=polarization u a b x y 0 0
 let E:=polarization u a b x y 1 1
 let F:=polarization u a b x y 0 1
 ![(D-E)/2,-Complex.I*(D+E)/2,F]
lemma chiral_square(D E F:ℂ):
 ((D-E)/2)^2+(-Complex.I*(D+E)/2)^2+F^2=F^2-D*E:=by
 have H:(-Complex.I*(D+E)/2)^2= -(D+E)^2/4:=by
  calc
   _=(Complex.I*Complex.I)*(D+E)^2/4:=by ring
   _=_:=by rw [Complex.I_mul_I];ring
 rw [H]
 ring
theorem actual_null_weyl_pair(u:Spinors)(a b:Fin 4)(x y:ℂ):
 norm3 (chiralFromWeyl u a b x y)= -x*y*(bracket u a b)^2:=by
 unfold norm3 chiralFromWeyl
 simp [Fin.sum_univ_succ]
 rw [←add_assoc,←neg_mul,chiral_square]
 unfold polarization bracket
 ring
theorem actual_polarized_DBI(u v:Spinors)(x y z w:ℂ):
 complexInvariant (composeChiral (chiralFromWeyl u 0 1 x y) (chiralFromWeyl v 2 3 z w))=
 16*x*y*z*w*(bracket u 0 1)^2*(bracket v 2 3)^2:=by
 rw [chiral_invariant,actual_null_weyl_pair,actual_null_weyl_pair]
 ring
theorem measured_DBI_vertex(u v:Spinors)(ha:bracket u 0 1≠0)(x y z w:ℂ):
 complexInvariant (composeChiral (chiralFromWeyl u 0 1 x y) (chiralFromWeyl v 2 3 z w))=
 16*x*y*z*w*gluonComponent 0 1 (F4Grade u v):=by
 rw [actual_polarized_DBI,F4_gluon_01 u v ha]
 ring
#print axioms real_DBI_invariant
#print axioms actual_polarized_DBI
#print axioms measured_DBI_vertex
end AdS5CFT4.SUSY.Ward.Coulomb
