import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
/-! # Actual left-right symmetric QSC Pμ monodromy algebra
Conventions are Marboe--Volin arXiv:1411.4758 equations (7)--(14),(31).
The physical Riemann-Hilbert equations/cuts and asymptotic data are
inputs; this file derives their exact finite matrix algebra including
the Pfaffian, not a generic abstract QQ toy or a proof of the QSC.
All five slots are coordinates of the genuine antisymmetric four-form
matrix with μ14=μ23. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Matrix Complex

structure Mu where
  a:ℂ
  b:ℂ
  c:ℂ
  d:ℂ
  e:ℂ
abbrev Vec:=Fin 4→ℂ
abbrev Mat:=Matrix (Fin 4) (Fin 4) ℂ

def matrix(m:Mu):Mat:=
  !![0,m.a,m.b,m.c; -m.a,0,m.c,m.d; -m.b,-m.c,0,m.e; -m.c,-m.d,-m.e,0]
def chi:Mat:=
  !![0,0,0,-1; 0,0,1,0; 0,-1,0,0; 1,0,0,0]
def pf(m:Mu):ℂ:=m.a*m.e-m.b*m.d+m.c^2
def tildeP(m:Mu)(p:Vec):Vec:=(matrix m*chi).mulVec p
def rawShift(m:Mu)(p:Vec):Mat:=fun i j=>matrix m i j-tildeP m p i*p j+tildeP m p j*p i

/-- Literal five-coordinate row of Eq.(31), obtained below from (11). -/
def shift(m:Mu)(p:Vec):Mu:=
  ⟨(1-p 1*p 2+p 0*p 3)*m.a+(p 1)^2*m.b-2*p 0*p 1*m.c+(p 0)^2*m.d,
   -(p 2)^2*m.a+(1+p 1*p 2+p 0*p 3)*m.b-2*p 0*p 2*m.c+(p 0)^2*m.e,
   -p 2*p 3*m.a+p 1*p 3*m.b+m.c-p 0*p 2*m.d+p 0*p 1*m.e,
   -(p 3)^2*m.a+2*p 1*p 3*m.c+(1-p 1*p 2-p 0*p 3)*m.d+(p 1)^2*m.e,
   -(p 3)^2*m.b+2*p 2*p 3*m.c-(p 2)^2*m.d+(1-p 0*p 3+p 1*p 2)*m.e⟩

theorem chi_square (m:Mu):(matrix m*chi)*(matrix m*chi)=pf m • (1:Mat):=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [matrix,chi,pf,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;>ring

theorem actual_rows(m:Mu)(p:Vec):matrix (shift m p)=rawShift m p:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [matrix,shift,rawShift,tildeP,chi,Matrix.mul_apply,Matrix.mulVec,Fin.sum_univ_four,dotProduct] <;>ring

theorem pf_invariant(m:Mu)(p:Vec):pf (shift m p)=pf m:=by
  unfold pf shift
  ring

theorem contraction_invariant(m:Mu)(p:Vec):tildeP (shift m p) p=tildeP m p:=by
  funext i
  fin_cases i <;>
    simp [tildeP,matrix,shift,chi,Matrix.mul_apply,Matrix.mulVec,Fin.sum_univ_four,dotProduct] <;>ring

theorem invert_shift(m:Mu)(p:Vec):
    matrix m=(fun i j=>matrix (shift m p) i j+
      tildeP (shift m p) p i*p j-tildeP (shift m p) p j*p i):=by
  rw [contraction_invariant,actual_rows]
  funext i j
  unfold rawShift
  ring

/-- If applying the branch action twice is the identity on a nonzero
P-vector, the physical unit Pfaffian constraint follows, not just ±1. -/
theorem unit_pf(m:Mu)(p:Vec)(h:p≠0)(D:tildeP m (tildeP m p)=p):pf m=1:=by
  have Q:tildeP m (tildeP m p)=pf m • p:=by
    unfold tildeP
    rw [Matrix.mulVec_mulVec,chi_square,Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [Q] at D
  have E:∃i:Fin 4,p i≠0:=by
    by_contra! K
    apply h
    funext i
    exact K i
  obtain ⟨i,Pi⟩:=E
  have R:=congrFun D i
  change pf m*p i=p i at R
  exact (mul_right_cancel₀ Pi (by simpa using R : pf m*p i=1*p i))

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.actual_rows
#print axioms AdS5CFT4.Perturbative.QSC.pf_invariant
#print axioms AdS5CFT4.Perturbative.QSC.unit_pf
