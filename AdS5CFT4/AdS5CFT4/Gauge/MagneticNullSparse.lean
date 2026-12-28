import AdS5CFT4.Gauge.MagneticNullConnection

/-! Actual support of the two-form in a null magnetic background.
Use exact sparse finite sums instead of reducing all 625 zero entries
of dense raised/stress expressions. These identities are generic
finite sums, then bound to the actual five-dimensional indices. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open Matrix Real

def u:I:=.inr (.inl 0)
def v:I:=.inr (.inl 1)
def x:I:=.inr (.inr 0)
def y:I:=.inr (.inr 1)
def r:I:=.inl ()

theorem cases5 (i:I):i=r∨i=u∨i=v∨i=x∨i=y:=by
  rcases i with i|i
  · cases i;exact Or.inl rfl
  · rcases i with i|i <;>fin_cases i <;>simp [r,u,v,x,y]

theorem sum5 (T:I→ℝ) : ∑i:I,T i = T r+T u+T v+T x+T y := by
  simp [r,u,v,x,y,Fintype.sum_sum_type,Fin.sum_univ_two]
  ring

def F (E B:ℝ) : I→I→ℝ :=
  fun i j=> if i=r ∧ j=u then E else if i=u ∧ j=r then -E else
    if i=x ∧ j=y then B else if i=y ∧ j=x then -B else 0

theorem row_r (E B:ℝ) (j:I):F E B r j=if j=u then E else 0:=by rcases cases5 j with rfl|rfl|rfl|rfl|rfl <;>norm_num [F,r,u,v,x,y]
theorem row_u (E B:ℝ) (j:I):F E B u j=if j=r then -E else 0:=by rcases cases5 j with rfl|rfl|rfl|rfl|rfl <;>norm_num [F,r,u,v,x,y]
theorem row_v (E B:ℝ) (j:I):F E B v j=0:=by rcases cases5 j with rfl|rfl|rfl|rfl|rfl <;>norm_num [F,r,u,v,x,y]
theorem row_x (E B:ℝ) (j:I):F E B x j=if j=y then B else 0:=by rcases cases5 j with rfl|rfl|rfl|rfl|rfl <;>norm_num [F,r,u,v,x,y]
theorem row_y (E B:ℝ) (j:I):F E B y j=if j=x then -B else 0:=by rcases cases5 j with rfl|rfl|rfl|rfl|rfl <;>norm_num [F,r,u,v,x,y]

theorem col_sum {n:Type*}[Fintype n][DecidableEq n]
    (g:n→ℝ) (q:n) (a b:ℝ) :
    (∑ l:n,a*g l*(if l=q then b else 0))=a*g q*b:=by
  rw [Finset.sum_eq_single q]
  · simp
  · intro c hc h
    simp [h]
  · simp

theorem pair_sum {n:Type*}[Fintype n][DecidableEq n]
    (g:n→n→ℝ) (p q:n) (a b:ℝ) :
    (∑ k:n,∑ l:n,(if k=p then a else 0)*g k l*(if l=q then b else 0))=
      a*g p q*b := by
  rw [Finset.sum_eq_single p]
  · simp only [if_true]
    exact col_sum (g p) q a b
  · intro k hk h
    simp [h]
  · simp

theorem inv_r (P W h:ℝ) (i:I):inverse5 P W h i r=if i=r then 1 else 0:=by
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>simp [inverse5,r,u,v,x,y]
theorem inv_u (P W h:ℝ) (i:I):inverse5 P W h i u=if i=v then 1/P else 0:=by
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>norm_num [inverse5,qi,lorentzInv,r,u,v,x,y]
theorem inv_x (P W h:ℝ) (i:I):inverse5 P W h i x=if i=x then 1/W else 0:=by
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>norm_num [inverse5,qi,lorentzInv,r,u,v,x,y]
theorem inv_y (P W h:ℝ) (i:I):inverse5 P W h i y=if i=y then 1/W else 0:=by
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>norm_num [inverse5,qi,lorentzInv,r,u,v,x,y]

#print axioms pair_sum
#print axioms row_r
#print axioms inv_u
end AdS5CFT4.Gauge.MagneticNull
