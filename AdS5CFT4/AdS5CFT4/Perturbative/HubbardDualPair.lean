import AdS5CFT4.Perturbative.PPWaveFermionFock

/-! Actual two-species occupancy sector of the dual Hubbard
Hamiltonian in Rej–Serban–Staudacher hep-th/0512077v2 Eq.(21).
One hole (absence of an up-electron) and one down-electron
(the doublon if its site also has an up-electron). The local
site energy is −U only when the two positions differ.
Work in a gauge without the common φ (restored separately
on a finite ring), so hole hopping has minus sign from the
particle-hole reordering, while down-electron hopping has
plus sign. Use literal exterior creation/contraction before
taking any relative-coordinate model. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Hubbard
open Complex Finset
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev Ind(ι:Type*):=Bool × ι
abbrev V(ι:Type*):=Ind ι→ℂ
abbrev F(ι:Type*):=ExteriorAlgebra ℂ (V ι)

def basis(i:Ind ι):V ι:=fun j=>if i=j then 1 else 0
def create(i:Ind ι)(w:F ι):F ι:=ExteriorAlgebra.ι ℂ (basis i)*w
def remove(i:Ind ι):F ι→ₗ[ℂ] F ι:=
  CliffordAlgebra.contractLeft (LinearMap.proj (R:=ℂ) (φ:=fun _ : Ind ι=>ℂ) i)
def pair(x y:ι):F ι:=create (false,x) (create (true,y) 1)
def hop(a b:Ind ι)(w:F ι):F ι:=create a (remove b w)
def n(i:Ind ι)(w:F ι):F ι:=hop i i w

theorem remove_hole(i x y:ι):
    remove (false,i) (pair x y)=if i=x then create (true,y) 1 else 0:=by
  unfold pair remove create
  rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι_mul]
  by_cases H:i=x <;>simp [basis,H,eq_comm]

theorem remove_down(i x y:ι):
    remove (true,i) (pair x y)=if i=y then -create (false,x) 1 else 0:=by
  unfold pair remove create
  rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι_mul]
  by_cases H:i=y <;>simp [basis,H,eq_comm]

theorem genuine_pair_nonzero(x y:ι):pair x y≠0:=by
  intro E
  have H:remove (true,y) (remove (false,x) (pair x y))=1:=by
    rw [remove_hole,if_pos rfl]
    unfold remove create
    rw [CliffordAlgebra.contractLeft_ι_mul]
    simp [basis]
  rw [E,map_zero,map_zero] at H
  exact zero_ne_one H

theorem hole_hop(i j x y:ι):
    hop (false,i) (false,j) (pair x y)=if j=x then pair i y else 0:=by
  unfold hop;rw [remove_hole]
  by_cases H:j=x <;>simp [H,pair,create]

theorem down_hop(i j x y:ι):
    hop (true,i) (true,j) (pair x y)=if j=y then pair x i else 0:=by
  unfold hop;rw [remove_down]
  by_cases H:j=y
  · simp only [H,if_pos,create,pair,mul_neg]
    rw [←mul_assoc,←mul_assoc]
    have E:=ExteriorAlgebra.ι_add_mul_swap (R:=ℂ) (basis (true,i)) (basis (false,x))
    have B:=eq_neg_of_add_eq_zero_left E
    rw [←neg_mul,B];simp
  · simp [H,create]

def site(i:ι)(w:F ι):F ι:=n (true,i) w - n (false,i) (n (true,i) w)

theorem site_pair(i x y:ι):
    site i (pair x y)=if i=y ∧ i≠x then pair x y else 0:=by
  unfold site n; rw [down_hop]
  by_cases Y:i=y
  · subst y;rw [if_pos rfl,hole_hop]
    by_cases X:i=x
    · subst x; simp
    · simp [X]
  · simp [Y,hop,create]

theorem contact_pair(x y:ι):
    ∑i:ι,site i (pair x y)=if x=y then 0 else pair x y:=by
  by_cases H:x=y
  · subst y; simp [site_pair]
  · rw [if_neg H,Finset.sum_eq_single y]
    · simp [site_pair,Ne.symm H]
    · intro i _ I; simp [site_pair,I]
    · simp

theorem sum_hole_backward(e:Equiv.Perm ι)(x y:ι):
    ∑i:ι,hop (false,i) (false,e i) (pair x y)=pair (e.symm x) y:=by
  simp only [hole_hop,e.apply_eq_iff_eq_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem sum_hole_forward(e:Equiv.Perm ι)(x y:ι):
    ∑i:ι,hop (false,e i) (false,i) (pair x y)=pair (e x) y:=by
  simp [hole_hop]

theorem sum_down_backward(e:Equiv.Perm ι)(x y:ι):
    ∑i:ι,hop (true,i) (true,e i) (pair x y)=pair x (e.symm y):=by
  simp only [down_hop,e.apply_eq_iff_eq_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem sum_down_forward(e:Equiv.Perm ι)(x y:ι):
    ∑i:ι,hop (true,e i) (true,i) (pair x y)=pair x (e y):=by
  simp [down_hop]

def dualH(e:Equiv.Perm ι)(t U:ℂ)(w:F ι):F ι:=
  t • (∑i:ι,(-hop (false,i) (false,e i) w-hop (false,e i) (false,i) w+
    hop (true,i) (true,e i) w+hop (true,e i) (true,i) w)) -
      U • (∑i:ι,site i w)

theorem actual_dual_pair(e:Equiv.Perm ι)(t U:ℂ)(x y:ι):
    dualH e t U (pair x y)=
      t • (-pair (e.symm x) y-pair (e x) y+pair x (e.symm y)+pair x (e y))-
      U • (if x=y then 0 else pair x y):=by
  unfold dualH
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    sum_hole_backward,sum_hole_forward,sum_down_backward,sum_down_forward,contact_pair]

#print axioms actual_dual_pair
#print axioms genuine_pair_nonzero
end AdS5CFT4.Perturbative.Hubbard
