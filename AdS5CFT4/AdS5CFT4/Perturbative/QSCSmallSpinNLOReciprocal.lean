import AdS5CFT4.Perturbative.QSCSmallSpinMuFullShift

/-! Literal first-order four P-gluing source, 1402.0871v3
Eqs.(4.27)-(4.36). The reciprocal parity of the source is
derived from the actual leading μ and linear unit Pfaffian,
provided the NLO μ continuation has the physical cut jump.
No claim that our upper-half-plane solution has this global
continued branch until that additional condition is proved. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex Matrix
open AdS5CFT4.Perturbative.QSC (Mu Vec matrix chi pf tildeP)
set_option backward.isDefEq.respectTransparency false

def addMu(n m:Mu):Mu:=⟨n.a+m.a,n.b+m.b,n.c+m.c,n.d+m.d,n.e+m.e⟩

def jumpMu(p q:Vec):Mu:=
  ⟨p 0*q 1-p 1*q 0,p 0*q 2-p 2*q 0,p 0*q 3-p 3*q 0,
    p 1*q 3-p 3*q 1,p 2*q 3-p 3*q 2⟩

def rhsP(n:Mu)(p:Vec):Vec:= -(tildeP n p)

theorem rhsP_rows(n:Mu)(p:Vec):
    rhsP n p=
      ![-n.c*p 0+n.b*p 1-n.a*p 2,-n.d*p 0+n.c*p 1-n.a*p 3,
        -n.e*p 0+n.c*p 2-n.b*p 3,-n.e*p 1+n.d*p 2-n.c*p 3]:=by
  funext i
  fin_cases i <;>
    simp [rhsP,tildeP,matrix,chi,Matrix.mul_apply,Matrix.mulVec,Fin.sum_univ_four,dotProduct] <;>ring

theorem lead_rhs(u:ℂ)(p:Vec):
    rhsP (spinMu u) p=![p 0-p 2,-p 1-p 3-speriod u*p 0,-p 2,p 3+speriod u*p 2]:=by
  rw [rhsP_rows]
  unfold spinMu speriod
  funext i
  fin_cases i <;>simp <;>ring

theorem actual_rhs_reciprocal(u:ℂ)(n:Mu)(p:Vec)(P:n.e-speriod u*n.b-2*n.c=0):
    let q:=rhsP (spinMu u) p
    let nt:=addMu n (jumpMu p q)
    let r:=rhsP n p
    let rt:=rhsP nt q
    rt 0= -r 0+r 2 ∧ rt 1=r 1+r 3+speriod u*r 0 ∧
      rt 2=r 2 ∧ rt 3= -r 3-speriod u*r 2:=by
  rcases n with ⟨a,b,c,d,e⟩
  change e-speriod u*b-2*c=0 at P
  have E:e=speriod u*b+2*c:=by linear_combination P
  subst e
  dsimp only
  rw [rhsP_rows,rhsP_rows (n:=⟨a,b,c,d,speriod u*b+2*c⟩),
      lead_rhs]
  unfold addMu jumpMu
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  constructor
  · ring
  constructor
  · ring
  constructor <;>ring

theorem actual_nlo_linear_pf(g:ℝ)(ε u:ℂ):
    (firstMu g ε u).e-speriod u*(firstMu g ε u).b-2*(firstMu g ε u).c=0:=by
  change mu34 g ε u-speriod u*firstMu13 g ε u-2*mu14 g ε u=0
  unfold mu34
  ring

theorem physical_nlo_rhs_reciprocal(g:ℝ)(G:0<g)(ε z:ℂ)(Z:z≠0)(n nt:Mu)
    (P:n.e-speriod (uniformU g z)*n.b-2*n.c=0)
    (C:nt=addMu n (jumpMu (actualP (2*Real.pi*g) 1 ε z) (actualP (2*Real.pi*g) 1 ε z⁻¹))):
    let r:=rhsP n (actualP (2*Real.pi*g) 1 ε z)
    let rt:=rhsP nt (actualP (2*Real.pi*g) 1 ε z⁻¹)
    rt 0= -r 0+r 2 ∧ rt 1=r 1+r 3+speriod (uniformU g z)*r 0 ∧
      rt 2=r 2 ∧ rt 3= -r 3-speriod (uniformU g z)*r 2:=by
  rw [C,actual_mu_gluing g 1 ε z G Z]
  exact actual_rhs_reciprocal _ n _ P

#print axioms physical_nlo_rhs_reciprocal
end AdS5CFT4.Perturbative.QSC.SmallSpin
