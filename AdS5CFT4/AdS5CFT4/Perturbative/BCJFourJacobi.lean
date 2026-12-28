import AdS5CFT4.Perturbative.BCJFourCurrent
import Mathlib.Tactic.LinearCombination
/-! # Actual on-shell four-gluon kinematic Jacobi
The three channels are (12|34), (23|14), (31|24).  The cubic-current
Jacobiator is cancelled by the literal quartic Yang–Mills contact term
distributed by color channel, not by choosing arbitrary Jacobi
numerators. Fu–Krasnov arXiv:1603.02033 equations (40),(49),(50)
give the physical vertex normalization; we independently prove the
on-shell cancellation in Lorentz components. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BCJFour
structure State where
  p : V
  q : V
  r : V
  w : V
  e : V
  f : V
  g : V
  h : V
  conserve : w= -(p+q+r)
  np : dot p p=0
  nq : dot q q=0
  nr : dot r r=0
  nw : dot w w=0
  ep : dot e p=0
  fq : dot f q=0
  gr : dot g r=0
  hw : dot h w=0

def S (A : State) : ℂ := dot (A.p+A.q) (A.p+A.q)
def T (A : State) : ℂ := dot (A.q+A.r) (A.q+A.r)
def U (A : State) : ℂ := dot (A.r+A.p) (A.r+A.p)

theorem null_gram (A : State) : dot A.p A.r= -dot A.p A.q-dot A.q A.r := by
  have H:=A.nw
  rw [A.conserve] at H
  simp only [dot_add,dot_add_right,dot_neg,dot_neg_right,A.np,A.nq,A.nr,
    dot_comm A.q A.p,dot_comm A.r A.p,dot_comm A.r A.q] at H
  linear_combination H/2

theorem last_transverse (A : State) : dot A.h A.r= -dot A.h A.p-dot A.h A.q := by
  have H:=A.hw
  rw [A.conserve,dot_neg_right,dot_add_right,dot_add_right] at H
  linear_combination -H

theorem mandelstam_S (A : State) : S A=2*dot A.p A.q := by
  simp [S,A.np,A.nq,dot_comm A.q A.p];ring
theorem mandelstam_T (A : State) : T A=2*dot A.q A.r := by
  simp [T,A.nq,A.nr,dot_comm A.r A.q];ring
theorem mandelstam_U (A : State) : U A= -2*dot A.p A.q-2*dot A.q A.r := by
  simp [U,A.nr,A.np,dot_comm A.r A.p,null_gram A];ring

theorem mandelstam_sum (A : State) : S A+T A+U A=0 := by
  rw [mandelstam_S,mandelstam_T,mandelstam_U];ring

def rawS (A : State) : ℂ := cubic A.p A.q A.r A.w A.e A.f A.g A.h
def rawT (A : State) : ℂ := cubic A.q A.r A.p A.w A.f A.g A.e A.h
def rawU (A : State) : ℂ := cubic A.r A.p A.q A.w A.g A.e A.f A.h
def qS (A : State) : ℂ := contact A.e A.f A.g A.h
def qT (A : State) : ℂ := contact A.f A.g A.e A.h
def qU (A : State) : ℂ := contact A.g A.e A.f A.h

def nS (A : State) : ℂ := rawS A+S A*qS A
def nT (A : State) : ℂ := rawT A+T A*qT A
def nU (A : State) : ℂ := rawU A+U A*qU A

theorem actual_kinematic_Jacobi (A : State) : nS A+nT A+nU A=0 := by
  simp only [nS,nT,nU,rawS,rawT,rawU,qS,qT,qU,contact,cubic_expand,
    mandelstam_S,mandelstam_T,mandelstam_U,A.conserve,dot_add,dot_add_right,
    dot_neg,dot_neg_right]
  simp only [A.np,A.nq,A.nr,
    dot_comm A.f A.e,dot_comm A.g A.e,dot_comm A.g A.f,dot_comm A.h A.e,
    dot_comm A.h A.f,dot_comm A.h A.g,dot_comm A.p A.e,dot_comm A.p A.f,
    dot_comm A.p A.g,dot_comm A.p A.h,dot_comm A.q A.e,dot_comm A.q A.f,
    dot_comm A.q A.g,dot_comm A.q A.h,dot_comm A.q A.p,dot_comm A.r A.e,
    dot_comm A.r A.f,dot_comm A.r A.g,dot_comm A.r A.h,dot_comm A.r A.p,
    dot_comm A.r A.q,A.ep,A.fq,A.gr,
    null_gram A,last_transverse A]
  ring
end AdS5CFT4.Perturbative.BCJFour
#print axioms AdS5CFT4.Perturbative.BCJFour.actual_kinematic_Jacobi
