import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel

/-! Universal canonical particle-hole convention for a pair of
commuting Weyl doublets and one fermionic quartet. This lemma
separates the short sign bookkeeping from the actual
infinite-dimensional oscillator endomorphism elaboration. -/
namespace AdS5CFT4.SUSY.Singleton.Canonical
abbrev BI:=Sum (Fin 2) (Fin 2)
abbrev SI:=Sum BI (Fin 4)
def aIdx(i:Fin 2):SI:=.inl (.inl i)
def bIdx(i:Fin 2):SI:=.inl (.inr i)
def cIdx(i:Fin 4):SI:=.inr i
def odd:SI→Bool
 | .inl _=>false
 | .inr _=>true
def signed{A:Type*}[Neg A](p q:Bool)(x:A):A:=if p&&q then -x else x

structure CanonicalData(A:Type*)[Ring A] where
 bc:BI→A
 ba:BI→A
 fc:Fin 4→A
 fa:Fin 4→A
 cc:∀i j,bc i*bc j=bc j*bc i
 aa:∀i j,ba i*ba j=ba j*ba i
 ac:∀i j,ba i*bc j-bc j*ba i=(if i=j then 1 else 0)
 fcc:∀i j,fc i*fc j+fc j*fc i=0
 faa:∀i j,fa i*fa j+fa j*fa i=0
 fac:∀i j,fa i*fc j+fc j*fa i=(if i=j then 1 else 0)
 bfc:∀i j,bc i*fc j=fc j*bc i
 bfa:∀i j,bc i*fa j=fa j*bc i
 bafc:∀i j,ba i*fc j=fc j*ba i
 bafa:∀i j,ba i*fa j=fa j*ba i

namespace CanonicalData
variable {A:Type*}[Ring A](o:CanonicalData A)

def up:SI→A
 | .inl (.inl i)=>o.bc (.inl i)
 | .inl (.inr i)=>o.ba (.inr i)
 | .inr i=>o.fc i

def down:SI→A
 | .inl (.inl i)=>o.ba (.inl i)
 | .inl (.inr i)=>-o.bc (.inr i)
 | .inr i=>o.fa i

def delta(i j:SI):A:=if i=j then 1 else 0

lemma b_distinct {i j:BI}(h:i≠j):o.ba i*o.bc j=o.bc j*o.ba i:=by
 exact sub_eq_zero.mp (by simpa [h] using o.ac i j)

theorem up_swap(i j:SI):o.up i*o.up j=signed (odd i) (odd j) (o.up j*o.up i):=by
 rcases i with (a|b)|c <;>rcases j with (d|e)|f <;>simp [up,odd,signed]
 · exact o.cc _ _
 · exact (o.b_distinct (i:=.inr e) (j:=.inl a) (by simp)).symm
 · exact o.bfc _ _
 · exact o.b_distinct (i:=.inr b) (j:=.inl d) (by simp)
 · exact o.aa _ _
 · exact o.bafc _ _
 · exact (o.bfc _ _).symm
 · exact (o.bafc _ _).symm
 · exact (add_eq_zero_iff_eq_neg.mp (o.fcc c f))

theorem down_swap(i j:SI):o.down i*o.down j=signed (odd i) (odd j) (o.down j*o.down i):=by
 rcases i with (a|b)|c <;>rcases j with (d|e)|f <;>simp [down,odd,signed]
 · exact o.aa _ _
 · exact o.b_distinct (i:=.inl a) (j:=.inr e) (by simp)
 · exact o.bafa _ _
 · exact (o.b_distinct (i:=.inl d) (j:=.inr b) (by simp)).symm
 · exact o.cc _ _
 · exact o.bfa _ _
 · exact (o.bafa _ _).symm
 · exact (o.bfa _ _).symm
 · exact (add_eq_zero_iff_eq_neg.mp (o.faa c f))

theorem down_up(i j:SI):o.down i*o.up j=signed (odd i) (odd j) (o.up j*o.down i)+delta i j:=by
 rcases i with (a|b)|c <;>rcases j with (d|e)|f <;>simp [down,up,odd,signed,delta]
 · have H:=o.ac (.inl a) (.inl d)
   simp at H
   rw [←H];abel
 · exact o.aa _ _
 · exact o.bafc _ _
 · exact o.cc _ _
 · have H:=o.ac (.inr e) (.inr b)
   have H2:(if e=b then (1:A) else 0)=(if b=e then 1 else 0):=by
     by_cases he:b=e
     · subst b;simp
     · simp [he,Ne.symm he]
   simp at H
   rw [H2] at H
   rw [←H];abel
 · exact o.bfc _ _
 · exact (o.bfa _ _).symm
 · exact (o.bafa _ _).symm
 · rw [←o.fac c f];abel

end CanonicalData
end AdS5CFT4.SUSY.Singleton.Canonical
