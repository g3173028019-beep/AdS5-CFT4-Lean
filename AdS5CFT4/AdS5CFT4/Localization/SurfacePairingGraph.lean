import AdS5CFT4.Localization.SurfacePairingColor
/-! The finite color count for a general Levi block decomposition
is a graph-color polynomial in the actual block cardinalities.
Each independent Wick orbit receives a block label, and adjacent
trace vertices must receive different labels. Given those labels,
each orbit has exactly its assigned block's number of color choices. -/
noncomputable section
open Finset
open scoped Classical
namespace AdS5CFT4.Localization.SurfacePairing
open AdS5CFT4.Protected.ColorLoops
open SurfaceWishart (rowPerm)

abbrev Vertex{q:ℕ}(p:Pairing q):=Orbits (rowPerm q p.val)
def vertex{q:ℕ}(p:Pairing q)(i:Fin q):Vertex p:=Quotient.mk _ i
def admissible{q:ℕ}{L:Type*}(p:Pairing q)(a:Vertex p→L):Prop:=
  ∀i,a (vertex p i)≠a (vertex p (finRotate q i))
def blockSize{N:ℕ}{L:Type*}(b:Fin N→L)(l:L):ℕ:=Fintype.card {i:Fin N//b i=l}

def graphEquiv{N q:ℕ}{L:Type*}(b:Fin N→L)(p:Pairing q):
    {u:Fin q→Fin N//permitted b u∧consistent (rowPerm q p.val) u}≃{c:Vertex p→Fin N//admissible p (b∘c)} where
  toFun u:=⟨coloringEquiv N (rowPerm q p.val) ⟨u.val,u.property.2⟩,u.property.1⟩
  invFun c:=⟨(coloringEquiv N (rowPerm q p.val)).symm c.val,
      c.property,((coloringEquiv N (rowPerm q p.val)).symm c.val).property⟩
  left_inv _:=rfl
  right_inv c:=Subtype.ext ((coloringEquiv N (rowPerm q p.val)).right_inv c.val)

def blockFiber{N:ℕ}{V L:Type*}(b:Fin N→L)(a:V→L):
    {c:V→Fin N//b∘c=a}≃(∀v:V,{i:Fin N//b i=a v}) where
  toFun c v:=⟨c.val v,congrFun c.property v⟩
  invFun f:=⟨fun v↦(f v).val,funext fun v↦(f v).property⟩
  left_inv c:=rfl
  right_inv f:=rfl
lemma fiber_count{N:ℕ}{V L:Type*}[Fintype V][Fintype L](b:Fin N→L)(a:V→L):
    Fintype.card {c:V→Fin N//b∘c=a}=∏v,blockSize b (a v):=by
  rw [Fintype.card_congr (blockFiber b a),Fintype.card_pi]
  rfl

def graphPoly{q:ℕ}{L:Type*}[Fintype L](size:L→ℕ)(p:Pairing q):ℕ:=
  ∑a:Vertex p→L,if admissible p a then ∏v:Vertex p,size (a v) else 0

theorem graph_exact{N q:ℕ}{L:Type*}[Fintype L][DecidableEq L](b:Fin N→L)(p:Pairing q):
    colorCount b p=graphPoly (blockSize b) p:=by
  calc
    _=Fintype.card {u:Fin q→Fin N//permitted b u∧consistent (rowPerm q p.val) u}:=by simp [colorCount,Fintype.card_subtype]
    _=Fintype.card {c:Vertex p→Fin N//admissible p (b∘c)}:=Fintype.card_congr (graphEquiv b p)
    _=∑c:Vertex p→Fin N,if admissible p (b∘c) then (1:ℕ) else 0:=by simp [Fintype.card_subtype]
    _=∑a:Vertex p→L,∑c:{c:Vertex p→Fin N//b∘c=a},if admissible p (b∘c.val) then (1:ℕ) else 0:=by
      rw [←Equiv.sum_comp (Equiv.sigmaFiberEquiv (fun c:Vertex p→Fin N↦b∘c)),Fintype.sum_sigma]
      rfl
    _=graphPoly (blockSize b) p:=by
      unfold graphPoly
      apply sum_congr rfl
      intro a _
      simp_rw [show ∀c:{c:Vertex p→Fin N//b∘c=a},b∘c.val=a from fun c↦c.property]
      rw [sum_const,nsmul_eq_mul,card_univ]
      change Fintype.card {c:Vertex p→Fin N//b∘c=a}*(if admissible p a then 1 else 0)=_
      by_cases H:admissible p a
      · simp only [H,if_true,mul_one]
        convert fiber_count b a using 1 <;> congr <;> exact Subsingleton.elim _ _
      · simp [H]
theorem general_color{N q:ℕ}{L:Type*}[Fintype L][DecidableEq L](Q:0<q)(b:Fin N→L)(σ:ℂ):
    generalMoment (q:=q) b σ=σ^q*∑p:Pairing q,(graphPoly (blockSize b) p:ℂ):=by
  rw [actual_finite Q]
  simp_rw [graph_exact]
#print axioms graph_exact
#print axioms general_color
end AdS5CFT4.Localization.SurfacePairing
