import AdS5CFT4.Perturbative.GiantCuntzTwoLoopForm

/-! Literal k=1 open Cuntz chain at symmetric real endpoint positions
ξ=−a, η=a, with the shared one-loop ground at z=0. The dimensionless
loop variable is t=λ/(4π²). The 2013 claim that the entire two-loop
Hamiltonian retains the same ground eigenvector is not true: the
actual normal-ordered quartic term creates two occupancies. This is
consistent with, and already addressed by, 1507.01595 §6 (6.7).
The energy coefficient at two loops is unaffected by this correction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantCuntz.OneSlot
open Complex
abbrev S:=ℕ→ℂ

def lift(f:S):State 1:=fun n=>f (n 0)
def lower(f:S):S:=fun n=>f (n+1)
def raise(f:S):S:=fun n=>if n=0 then 0 else f (n-1)
def p0(f:S):S:=fun n=>if n=0 then f n else 0

theorem lift_lower(f:S):lift (lower f)=ann 0 (lift f):=by
  funext n
  simp [lift,lower,ann,up]
theorem lift_raise(f:S):lift (raise f)=cre 0 (lift f):=by
  funext n
  simp [lift,raise,cre,down]
theorem lift_p0(f:S):lift (p0 f)=vacuumProjection 0 (lift f):=rfl

def ket(j:ℕ):S:=fun n=>if n=j then 1 else 0

theorem zero_coherent:coherent (fun (_:Fin 1)=>0)=lift (ket 0):=by
  funext n
  by_cases H:n 0=0 <;> simp [coherent,amplitude,lift,ket,H,zero_pow]

theorem actual_sym_ground(a:ℝ):groundState (-(a:ℂ)) (a:ℂ) 1=lift (ket 0):=by
  have H:coords (-(a:ℂ)) (a:ℂ) 1=(fun (_:Fin 1)=>0):=by
    funext i
    have I:i=0:=Subsingleton.elim _ _
    subst i
    norm_num [coords,line,point] <;> ring
  rw [groundState,H,zero_coherent]

def firstBond(a:ℝ)(f:S):S:=fun n=>lower f n+(a:ℂ)*f n
def nextBond(a:ℝ)(f:S):S:=fun n=>(a:ℂ)*f n-lower f n
def firstAdj(a:ℝ)(f:S):S:=fun n=>raise f n+(a:ℂ)*f n
def nextAdj(a:ℝ)(f:S):S:=fun n=>(a:ℂ)*f n-raise f n

/-- The actual boundary sites are precisely the same original ones,
now with two symmetric real c-number giant coordinates. -/
theorem binds_first(a:ℝ)(f:S):lift (firstBond a f)=edge (-(a:ℂ)) (a:ℂ) (lift f) 0:=by
  funext n
  simp [firstBond,lower,lift,edge,site,ann,up]
theorem binds_next(a:ℝ)(f:S):lift (nextBond a f)=edge (-(a:ℂ)) (a:ℂ) (lift f) 1:=by
  funext n
  simp [nextBond,lower,lift,edge,site,ann,up]

def h1(a:ℝ)(f:S):S:=fun n=> (firstAdj a (firstBond a f) n+nextAdj a (nextBond a f) n)/2
def second(f:S):S:=fun n=> -2*lower f n
def secondAdj(f:S):S:=fun n=> -2*raise f n

def h2(a:ℝ)(f:S):S:=fun n=> -(firstAdj a (firstAdj a (firstBond a (firstBond a f))) n+
    nextAdj a (nextAdj a (nextBond a (nextBond a f))) n+
    secondAdj (p0 (second f)) n)/8

theorem actual_h1_diag(a:ℝ)(f:S)(n:ℕ):h1 a f n=(if n=0 then (a:ℂ)^2 else 1+(a:ℂ)^2)*f n:=by
  cases n <;> simp [h1,firstAdj,firstBond,nextAdj,nextBond,lower,raise] <;> ring

theorem two_loop_on_vacuum(a:ℝ)(n:ℕ):
    h2 a (ket 0) n= -(a:ℂ)^4/4*ket 0 n-(a:ℂ)^2/4*ket 2 n:=by
  rcases n with _|n
  · norm_num [h2,firstAdj,firstBond,nextAdj,nextBond,secondAdj,p0,second,lower,raise,ket] <;> ring
  rcases n with _|n
  · norm_num [h2,firstAdj,firstBond,nextAdj,nextBond,secondAdj,p0,second,lower,raise,ket] <;> ring
  rcases n with _|n
  · norm_num [h2,firstAdj,firstBond,nextAdj,nextBond,secondAdj,p0,second,lower,raise,ket] <;> ring
  · simp [h2,firstAdj,firstBond,nextAdj,nextBond,secondAdj,p0,second,lower,raise,ket,
      show n+3≠2 by omega] <;> ring

theorem not_two_loop_eigenvector(a:ℝ)(A:a≠0):
    ¬∃ c:ℂ,∀ n,h2 a (ket 0) n=c*ket 0 n:=by
  rintro ⟨c,H⟩
  have T:=H 2
  rw [two_loop_on_vacuum] at T
  norm_num [ket] at T
  exact A T

def firstCorrection(a:ℝ):S:=fun n=>(a:ℂ)^2/4*ket 2 n

/-- Actual first-order perturbed eigenstate equation;
the unique one-loop ground energy a² and two-loop correction −a⁴/4
are independently measured. The |2> correction is not imposed by
a fit to the relativistic spectrum. -/
theorem first_correction_equation(a:ℝ)(n:ℕ):
    h1 a (firstCorrection a) n-(a:ℂ)^2*firstCorrection a n=
      -(h2 a (ket 0) n+(a:ℂ)^4/4*ket 0 n):=by
  rw [actual_h1_diag,two_loop_on_vacuum]
  by_cases N:n=0
  · subst n;norm_num [firstCorrection,ket] <;> ring
  · by_cases M:n=2
    · subst n;norm_num [firstCorrection,ket] <;> ring
    · simp [N,M,firstCorrection,ket]

theorem response_energy(a:ℝ):h2 a (firstCorrection a) 0= -(a:ℂ)^4/16:=by
  norm_num [h2,firstCorrection,firstAdj,firstBond,nextAdj,nextBond,secondAdj,p0,second,lower,raise,ket] <;> ring

#print axioms not_two_loop_eigenvector
#print axioms first_correction_equation
#print axioms response_energy
end AdS5CFT4.Perturbative.GiantCuntz.OneSlot
