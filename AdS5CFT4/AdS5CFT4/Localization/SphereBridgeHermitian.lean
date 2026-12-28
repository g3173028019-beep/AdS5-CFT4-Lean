import AdS5CFT4.Localization.SphereBridgePrecision
import AdS5CFT4.Protected.HermitianWickDictionary
/-! # Original non-Abelian Hermitian chain in its actual real frame
Use the genuine N² coordinate Hermitian matrix from the previously
checked sphere Wick bridge. The actual trace kinetic action equals
the real-coordinate Dirichlet quadratic action exactly, for all
finite ranks, off-diagonal components included. -/
noncomputable section
open Matrix Finset MeasureTheory Complex
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected.WickReal.Herm
abbrev MatN(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
theorem material_sub{N:ℕ}(u v:Edge N→ℝ):material (u-v)=material u-material v:=by
  ext i j
  rw [Matrix.sub_apply]
  unfold material
  split_ifs <;>simp [Pi.sub_apply,Complex.ofReal_sub] <;>ring
theorem paired_entry{N:ℕ}(u:Edge N→ℝ)(i j:Fin N):
    material u i j*material u j i=(((u (i,j):ℂ)^2+(u (j,i):ℂ)^2)/2):=by
  rcases lt_trichotomy i j with H|H|H
  · simp [material,H,H.ne,H.ne',H.not_gt]
    ring_nf;norm_num [Complex.I_sq]
    linear_combination ((u (i,j):ℂ)^2+(u (j,i):ℂ)^2)*norm_s
  · subst j;simp [material];ring
  · simp [material,H,H.ne,H.ne',H.not_gt]
    ring_nf;norm_num [Complex.I_sq]
    linear_combination ((u (i,j):ℂ)^2+(u (j,i):ℂ)^2)*norm_s
theorem actual_trace_square{N:ℕ}(u:Edge N→ℝ):
    Matrix.trace (material u*material u)=∑e:Edge N,(u e:ℂ)^2:=by
  change (∑i:Fin N,∑j:Fin N,material u i j*material u j i)=_
  simp_rw [paired_entry,←sum_div]
  rw [Fintype.sum_prod_type]
  have E:(∑i:Fin N,∑j:Fin N,(u (j,i):ℂ)^2)=∑i:Fin N,∑j:Fin N,(u (i,j):ℂ)^2:=by
    rw [sum_comm]
  simp_rw [sum_add_distrib]
  rw [E]
  ring
def materialPath{N m:ℕ}(x:Fin (m+1)→Edge N→ℝ)(j:Fin (m+1)):MatN N:=
    material (x j)
def chainAction{N m:ℕ}(d:Fin m→ℝ)(x:Fin (m+1)→Edge N→ℝ):ℂ:=
    ∑i:Fin m,Matrix.trace ((materialPath x i.succ-materialPath x i.castSucc)*
      (materialPath x i.succ-materialPath x i.castSucc))/(2*(d i:ℂ))
def scalarAction{N m:ℕ}(d:Fin m→ℝ)(x:Fin (m+1)→Edge N→ℝ)(e:Edge N):ℝ:=
    ∑i:Fin m,(x i.succ e-x i.castSucc e)^2/(2*d i)
theorem true_matrix_chain_action{N m:ℕ}(d:Fin m→ℝ)(x:Fin (m+1)→Edge N→ℝ):
    chainAction d x=(∑e:Edge N,scalarAction d x e:ℝ):=by
  unfold chainAction materialPath scalarAction
  simp_rw [←material_sub,actual_trace_square,Pi.sub_apply,sum_div]
  push_cast
  rw [sum_comm]
/-- True finite product of independent increment vectors, one
for every real Hermitian coordinate (N²). -/
abbrev ColourState(N m:ℕ):Type:=Edge N→cartan m
def colourMeasure(N m:ℕ):Measure (ColourState N m):=Measure.pi (fun _:Edge N↦gaussianCartan m)
def colourBridge{N m:ℕ}(d:Fin m→ℝ)(i:ℕ)(z:ColourState N m):Edge N→ℝ:=fun e↦bridge d i (z e)
def matrixBridge{N m:ℕ}(g:ℝ)(d:Fin m→ℝ)(i:ℕ)(z:ColourState N m):MatN N:=
    material (fun e↦g/Real.sqrt (totalArea d)*colourBridge d i z e)
theorem matrix_is_hermitian{N m:ℕ}(g:ℝ)(d:Fin m→ℝ)(i:ℕ)(z:ColourState N m):
    (matrixBridge g d i z).IsHermitian:=hermitian _
theorem matrix_bridge_endpoint_zero{N m:ℕ}(g:ℝ)(d:Fin m→ℝ)(z:ColourState N m):
    matrixBridge g d 0 z=0:=by
  ext i j
  simp [matrixBridge,colourBridge,material,bridge_zero] <;>split_ifs <;>simp
theorem matrix_bridge_endpoint_last{N m:ℕ}(g:ℝ)(d:Fin m→ℝ)(A:totalArea d≠0)(z:ColourState N m):
    matrixBridge g d m z=0:=by
  ext i j
  simp [matrixBridge,colourBridge,material,bridge_last d A] <;>split_ifs <;>simp
#print axioms actual_trace_square
#print axioms true_matrix_chain_action
#print axioms matrix_bridge_endpoint_last
end AdS5CFT4.Localization.SphereBridge
