import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
/-! # Actual rational product over a rectangular instanton label grid
Dorigoni--Green--Wen arXiv:2102.09537 Eq. (3.17), footnote 10:
the all-Young-diagram reduction to these rectangle/partial-
transpose sectors is explicitly a supplied conjectural physical
input. We prove the genuine finite rectangle product identity
for every nonzero denominator, not that combinatorial reduction.
-/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.InstantonRectangle

def shift (v:ℂ)(k:ℤ):ℂ:=v+Complex.I*(k:ℂ)
def cell (v:ℂ)(k:ℤ):ℂ:=shift v k^2/(shift v k^2+1)
def ratio (v:ℂ)(k:ℤ):ℂ:=shift v k^2/(shift v (k-1)*shift v (k+1))
theorem factor_den(v:ℂ)(k:ℤ):shift v k^2+1=shift v (k-1)*shift v (k+1):=by
  unfold shift
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring
theorem cell_ratio(v:ℂ)(k:ℤ):cell v k=ratio v k:=by
  rw [cell,ratio,factor_den]

/-- The rectangular product telescopes twice, not only in a few
small Young diagrams. Indices are the actual finite range cells. -/
theorem row_product(v:ℂ)(nz:∀k:ℤ,shift v k≠0)(b:ℤ)(p:ℕ):
    (∏a∈range p,ratio v ((a:ℤ)+b))=
      shift v b*shift v ((p:ℤ)+b-1)/(shift v (b-1)*shift v ((p:ℤ)+b)):=by
  induction p with
  | zero=>
      simp only [prod_range_zero,Nat.cast_zero,zero_add]
      field_simp [nz b,nz (b-1)]
  | succ p ih=>
      rw [prod_range_succ,ih]
      unfold ratio
      push_cast
      have E:(p:ℤ)+1+b-1=p+b:=by omega
      have F:(p:ℤ)+1+b=p+b+1:=by omega
      rw [E,F]
      field_simp [nz b,nz (b-1),nz ((p:ℤ)+b-1),nz ((p:ℤ)+b),nz ((p:ℤ)+b+1)]

theorem outer_product(v:ℂ)(nz:∀k:ℤ,shift v k≠0)(p q:ℕ):
    (∏b∈range q,shift v (b:ℤ)*shift v ((p:ℤ)+b-1)/
      (shift v ((b:ℤ)-1)*shift v ((p:ℤ)+b)))=
    shift v ((q:ℤ)-1)*shift v ((p:ℤ)-1)/
      (shift v (-1)*shift v ((p:ℤ)+q-1)):=by
  induction q with
  | zero=>
    simp only [prod_range_zero,Nat.cast_zero,zero_sub,add_zero]
    field_simp [nz (-1),nz ((p:ℤ)-1)]
  | succ q ih=>
    rw [prod_range_succ,ih]
    push_cast
    have E:(q:ℤ)+1-1=q:=by omega
    have F:(p:ℤ)+((q:ℤ)+1)-1=p+q:=by omega
    rw [E,F]
    field_simp [nz ((q:ℤ)-1),nz ((p:ℤ)-1),nz (-1),nz ((p:ℤ)+q-1),
      nz (q:ℤ),nz ((p:ℤ)+q)]

def rectangle(v:ℂ)(p q:ℕ):ℂ:=∏a∈range p,∏b∈range q,cell v ((a:ℤ)+(b:ℤ))
def edgeFactor(v:ℂ)(p q:ℕ):ℂ:=
  shift v ((p:ℤ)-1)*shift v ((q:ℤ)-1)/(shift v (-1)*shift v ((p:ℤ)+q-1))

theorem actual_rectangle(v:ℂ)(nz:∀k:ℤ,shift v k≠0)(p q:ℕ):
    rectangle v p q=edgeFactor v p q:=by
  unfold rectangle edgeFactor
  simp_rw [cell_ratio]
  rw [prod_comm]
  simp_rw [row_product _ nz]
  rw [outer_product _ nz,mul_comm (shift v ((q:ℤ)-1))]

#print axioms factor_den
#print axioms row_product
#print axioms actual_rectangle
end AdS5CFT4.Localization.InstantonRectangle
