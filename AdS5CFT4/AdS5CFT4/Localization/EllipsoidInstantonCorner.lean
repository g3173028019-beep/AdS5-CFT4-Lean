import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic
/-! # Genuine fixed-point corner at the tuned ellipsoid mass
For the U(N)/SU(N) Nekrasov adjoint-hyper fixed point formula
(Pestun arXiv:0712.2824 Eq.5.11; Okuda–Pestun 1004.1222)
the equivariant mass is m_N=Q/2+im=b, not zero. A nonempty
finite Young diagram necessarily has a box with zero arm and
leg. At that corner the actual self-pair E_ii equals ε₂, so
one hyper factor vanishes when m_N is ε₂ or ε₁. The statement is
for the fixed point rational expression with regular denominators,
not a proof of general ADHM localization or instanton moduli.
-/
open Finset Complex
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidInstantonCorner

abbrev Box:=ℕ×ℕ
abbrev Diagram:=Finset Box
def rowWidth(Y:Diagram)(r:ℕ):ℕ:=(Y.filter (fun p ↦p.1=r)).sup (fun p ↦p.2+1)
def colHeight(Y:Diagram)(c:ℕ):ℕ:=(Y.filter (fun p ↦p.2=c)).sup (fun p ↦p.1+1)
def arm(Y:Diagram)(p:Box):ℤ:=(rowWidth Y p.1:ℤ)-(p.2:ℤ)-1
def leg(Y:Diagram)(p:Box):ℤ:=(colHeight Y p.2:ℤ)-(p.1:ℤ)-1

theorem corner {Y:Diagram}(Y0:Y.Nonempty):
    ∃p∈Y,arm Y p=0 ∧ leg Y p=0:=by
  let f:Box→ℕ:=fun p ↦p.1+p.2
  have N:(Y.image f).Nonempty:=Y0.image f
  have H:((Y.image f).max' N)∈Y.image f:=max'_mem _ _
  obtain ⟨p,P,E⟩:=mem_image.mp H
  have M(q:Box)(Q:q∈Y):f q≤f p:=by
    rw [E]
    exact le_max' _ _ (mem_image_of_mem f Q)
  have A:rowWidth Y p.1=p.2+1:=by
    apply le_antisymm
    · unfold rowWidth
      apply Finset.sup_le
      intro q Q
      have K:=mem_filter.mp Q
      have L:=M q K.1
      unfold f at L
      omega
    · unfold rowWidth
      exact le_sup (f:=fun q:Box ↦q.2+1) (mem_filter.mpr ⟨P,rfl⟩)
  have B:colHeight Y p.2=p.1+1:=by
    apply le_antisymm
    · unfold colHeight
      apply Finset.sup_le
      intro q Q
      have K:=mem_filter.mp Q
      have L:=M q K.1
      unfold f at L
      omega
    · unfold colHeight
      exact le_sup (f:=fun q:Box ↦q.1+1) (mem_filter.mpr ⟨P,rfl⟩)
  refine ⟨p,P,?_⟩
  unfold arm leg
  rw [A,B]
  push_cast
  constructor <;>ring

def weight {N:ℕ}(a:Fin N→ℝ)(Y:Fin N→Diagram)(e1 e2:ℝ)(i j:Fin N)(p:Box):ℂ:=
  Complex.I*((a i-a j:ℝ):ℂ)-(e1:ℂ)*(leg (Y j) p:ℂ)+(e2:ℂ)*((arm (Y i) p:ℂ)+1)

def factor(e1 e2:ℝ)(m E:ℂ):ℂ:=(E-m)*((e1+e2:ℝ)-E-m)/(E*((e1+e2:ℝ)-E))

def fixedPoint {N:ℕ}(a:Fin N→ℝ)(Y:Fin N→Diagram)(e1 e2:ℝ)(m:ℂ):ℂ:=
  ∏i:Fin N,∏j:Fin N,∏p∈Y i,factor e1 e2 m (weight a Y e1 e2 i j p)

theorem self_corner {N:ℕ}(a:Fin N→ℝ)(Y:Fin N→Diagram)(e1 e2:ℝ)(i:Fin N)(p:Box)
    (A:arm (Y i) p=0)(L:leg (Y i) p=0):
    weight a Y e1 e2 i i p=(e2:ℂ):=by simp [weight,A,L]

theorem numerator_corner(e1 e2:ℝ):
    factor e1 e2 (e1:ℂ) (e2:ℂ)=0 ∧factor e1 e2 (e2:ℂ) (e2:ℂ)=0:=by
  unfold factor
  push_cast
  constructor
  · rw [show (e1:ℂ)+(e2:ℂ)-(e2:ℂ)-(e1:ℂ)=0 by ring];simp
  · simp

theorem vanish {N:ℕ}(a:Fin N→ℝ)(Y:Fin N→Diagram)(e1 e2:ℝ)
    (H:∃i,(Y i).Nonempty):
    fixedPoint a Y e1 e2 (e1:ℂ)=0 ∧fixedPoint a Y e1 e2 (e2:ℂ)=0:=by
  obtain ⟨i,I⟩:=H
  obtain ⟨p,P,A,L⟩:=corner I
  constructor <;>
    (unfold fixedPoint;apply prod_eq_zero (mem_univ i);apply prod_eq_zero (mem_univ i);
      apply prod_eq_zero P;rw [self_corner a Y e1 e2 i p A L])
  · exact (numerator_corner e1 e2).1
  · exact (numerator_corner e1 e2).2

theorem empty_weight {N:ℕ}(a:Fin N→ℝ)(e1 e2:ℝ)(m:ℂ):
    fixedPoint a (fun _ ↦∅) e1 e2 m=1:=by simp [fixedPoint]

#print axioms corner
#print axioms vanish
end AdS5CFT4.Localization.EllipsoidInstantonCorner
