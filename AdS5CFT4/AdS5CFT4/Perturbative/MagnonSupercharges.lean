import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! # The genuine short (2|2) residual-symmetry representation

Q and S below act on two scalar and two fermion basis states, with the two
ε contractions carrying the dynamic vacuum markers. On an asymptotic
plane wave the marker is evaluated by its translation character (next
module). Check the anticommutators on arbitrary complex state amplitudes,
not just squared eigenvalue labels. We use a single centrally extended
su(2|2) factor of the decompactified planar magnon symmetry. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep
abbrev Spinor:=Bool→ℂ
abbrev State:=Spinor×Spinor
def sg (i : Bool) : ℂ:=if i then -1 else 1
def eps (i j : Bool) : ℂ:=if i=j then 0 else sg i
def δ (i j : Bool) : ℂ:=if i=j then 1 else 0
def mul (s : ℂ) (v : State) : State:=(fun r=>s*v.1 r,fun r=>s*v.2 r)
def grade (v : State) : State:=(v.1,fun r=> -v.2 r)
def Q (a b : ℂ) (i j : Bool) (v : State) : State:=
  (fun r=>b*sg i*sg j*δ r (!j)*v.2 (!i), fun r=>a*δ r i*v.1 j)
def S (c d : ℂ) (j i : Bool) (v : State) : State:=
  (fun r=>d*δ r j*v.2 i,fun r=>c*sg j*sg i*δ r (!i)*v.1 (!j))

/-- The two ordinary traceless generators act in their respective doublets.
The very same even expression is obtained from the odd anticommutator. -/
def even (n C : ℂ) (i a j b : Bool) (v : State) : State:=
  (fun r=>n*δ i j*(δ r b*v.1 a-δ a b*v.1 r/2)+δ i j*δ a b*C*v.1 r,
   fun r=>n*δ a b*(δ r i*v.2 j-δ i j*v.2 r/2)+δ i j*δ a b*C*v.2 r)

theorem QQ (a b : ℂ) (i j k l : Bool) (v : State) :
    Q a b i j (Q a b k l v)+Q a b k l (Q a b i j v)=mul (a*b*eps i k*eps j l) v:=by
  ext r <;>cases i <;>cases j <;>cases k <;>cases l <;>cases r <;>simp [Q,mul,eps,δ,sg] <;>ring

theorem SS (c d : ℂ) (i j k l : Bool) (v : State) :
    S c d i j (S c d k l v)+S c d k l (S c d i j v)=mul (c*d*eps i k*eps j l) v:=by
  ext r <;>cases i <;>cases j <;>cases k <;>cases l <;>cases r <;>simp [S,mul,eps,δ,sg] <;>ring

theorem QS (a b c d : ℂ) (i j k l : Bool) (v : State) :
    Q a b i j (S c d l k v)+S c d l k (Q a b i j v)=
      even (a*d-b*c) ((a*d+b*c)/2) i j k l v:=by
  ext r <;>cases i <;>cases j <;>cases k <;>cases l <;>cases r <;>simp [Q,S,even,δ,sg] <;>ring

theorem odd (a b : ℂ) (i j : Bool) (v : State) :
    Q a b i j (grade v)= -grade (Q a b i j v) ∧ S a b i j (grade v)= -grade (S a b i j v):=by
  constructor <;>ext r <;>simp [Q,S,grade]

theorem shortening (a b c d : ℂ) (N : a*d-b*c=1) :
    ((a*d+b*c)/2)^2-(a*b)*(c*d)=1/4:=by
  calc _=(a*d-b*c)^2/4:=by ring
       _=1/4:=by rw [N];ring

end AdS5CFT4.Perturbative.MagnonRep
#print axioms AdS5CFT4.Perturbative.MagnonRep.QS
#print axioms AdS5CFT4.Perturbative.MagnonRep.shortening
