import AdS5CFT4.Perturbative.MagnonCyclicActions

/-! Generic actual 16-state two-magnon cyclicity. Two
explicit finite 2×2 elimination determinants suffice;
this is not a dimension-count assumption about long
representations. The statement is purely about the literal
braided matrices and their invariant submodules. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
open Complex Finset

theorem mem_scale_cancel(V:Submodule ℂ Tensor){c:ℂ}{x:Tensor}(C:c≠0)(H:c•x∈V):x∈V:=by
  have J:=V.smul_mem c⁻¹ H
  rwa [smul_smul,inv_mul_cancel₀ C,one_smul] at J

theorem eliminate_pair(V:Submodule ℂ Tensor){a b c d:ℂ}{x y:Tensor}
    (D:a*d-b*c≠0)(A:a•x+b•y∈V)(B:c•x+d•y∈V):x∈V ∧ y∈V:=by
  have J:=V.sub_mem (V.smul_mem d A) (V.smul_mem b B)
  have K:=V.sub_mem (V.smul_mem a B) (V.smul_mem c A)
  have E:d•(a•x+b•y)-b•(c•x+d•y)=(a*d-b*c)•x:=by
    funext i j
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
    ring
  have F:a•(c•x+d•y)-c•(a•x+b•y)=(a*d-b*c)•y:=by
    funext i j
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
    ring
  rw [E] at J
  rw [F] at K
  exact ⟨mem_scale_cancel V D J,mem_scale_cancel V D K⟩

theorem literal_cyclic_basis(V:Submodule ℂ Tensor)(a b c d A B C D U:ℂ)
    (a0:a≠0)(A0:A≠0)(d0:d≠0)(D0:D≠0)(U0:U≠0)
    (T0:a*U⁻¹*C-U*A*c≠0)(W0:U^2*A*d-b*C≠0)
    (top:ket (bos false) (bos false)∈V)
    (Q:∀ i j x,x∈V→tensorQ a b A B U i j x∈V)
    (S:∀ j i x,x∈V→tensorS c d C D U j i x∈V):
    ∀x y:Ix,ket x y∈V:=by
  have mixed0(i:Bool):ket (fer i) (bos false)∈V ∧ ket (bos false) (fer i)∈V:=by
    have J:=Q i false _ top
    have K:=S true (!i) _ top
    rw [q_top] at J
    rw [s_top] at K
    apply eliminate_pair V (a:=a) (b:=U*A) (c:=sg i*c) (d:=sg i*U⁻¹*C) _ J K
    rw [show a*(sg i*U⁻¹*C)-(U*A)*(sg i*c)=sg i*(a*U⁻¹*C-U*A*c) by ring]
    exact mul_ne_zero (by cases i <;>simp [sg]) T0
  have cross(i:Bool):ket (bos true) (bos false)∈V ∧ ket (fer i) (fer (!i))∈V:=by
    have J:=Q (!i) false _ (mixed0 i).1
    have K:=S true i _ (mixed0 i).1
    rw [q_cross] at J
    rw [s_cross] at K
    apply eliminate_pair V (a:=-b*sg i) (b:=-U*A) (c:=d) (d:=U⁻¹*C*sg i) _ J K
    have E:(-b*sg i)*(U⁻¹*C*sg i)-(-U*A)*d=U⁻¹*(U^2*A*d-b*C):=by
      cases i <;>simp [sg] <;>field_simp [U0] <;>ring
    rw [E]
    exact mul_ne_zero (inv_ne_zero U0) W0
  have rev:ket (bos false) (bos true)∈V:=by
    have J:=S true false _ (mixed0 false).2
    rw [s_cross_reverse] at J
    have K:=V.sub_mem J (V.smul_mem (-c*sg false) (cross true).2)
    change (-c*sg false)•ket (fer true) (fer false)+(U⁻¹*D)•ket (bos false) (bos true)-(-c*sg false)•ket (fer true) (fer false)∈V at K
    rw [add_sub_cancel_left] at K
    exact mem_scale_cancel V (mul_ne_zero (inv_ne_zero U0) D0) K
  have mixed1(i:Bool):ket (fer i) (bos true)∈V ∧ ket (bos true) (fer i)∈V:=by
    have J:=Q i false _ rev
    have K:=Q i false _ (cross false).1
    rw [q_mixed_left] at J
    rw [q_mixed_right] at K
    exact ⟨mem_scale_cancel V a0 J,mem_scale_cancel V (mul_ne_zero U0 A0) K⟩
  have bb1:ket (bos true) (bos true)∈V:=by
    have J:=S true false _ (mixed1 false).1
    rw [s_bottom_bos] at J
    exact mem_scale_cancel V d0 J
  have ff(i j:Bool):ket (fer i) (fer j)∈V:=by
    by_cases E:i=j
    · subst j
      have J:=Q i false _ (mixed0 i).1
      rw [q_identical_fer] at J
      exact mem_scale_cancel V (mul_ne_zero (neg_ne_zero.mpr U0) A0) J
    · have K:j= !i:=by cases i <;>cases j <;>simp_all
      rw [K]
      exact (cross i).2
  intro x y
  rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩
  cases p <;>cases q
  · cases i <;>cases j
    · exact top
    · exact rev
    · exact (cross false).1
    · exact bb1
  · cases i
    · exact (mixed0 j).2
    · exact (mixed1 j).2
  · cases j
    · exact (mixed0 i).1
    · exact (mixed1 i).1
  · exact ff i j

theorem ket_resolution(w:Tensor):
    w=∑x:Ix,∑y:Ix,(w x y)•ket x y:=by
  funext i j
  rcases i with ⟨a,b⟩;rcases j with ⟨c,d⟩
  cases a <;>cases b <;>cases c <;>cases d <;>simp [ket,Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_apply,Pi.smul_apply]

theorem literal_cyclic(V:Submodule ℂ Tensor)(a b c d A B C D U:ℂ)
    (a0:a≠0)(A0:A≠0)(d0:d≠0)(D0:D≠0)(U0:U≠0)
    (T0:a*U⁻¹*C-U*A*c≠0)(W0:U^2*A*d-b*C≠0)
    (top:ket (bos false) (bos false)∈V)
    (Q:∀ i j x,x∈V→tensorQ a b A B U i j x∈V)
    (S:∀ j i x,x∈V→tensorS c d C D U j i x∈V):
    ∀w:Tensor,w∈V:=by
  have K:=literal_cyclic_basis V a b c d A B C D U a0 A0 d0 D0 U0 T0 W0 top Q S
  intro w
  rw [ket_resolution w]
  apply V.sum_mem
  intro x _
  apply V.sum_mem
  intro y _
  exact V.smul_mem (w x y) (K x y)

#print axioms literal_cyclic_basis
#print axioms literal_cyclic
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
