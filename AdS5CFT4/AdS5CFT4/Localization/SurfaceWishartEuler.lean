import AdS5CFT4.Localization.SurfaceWishartMeasured
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! The actual two-color Wick cycle inequality is a linear-dimension
theorem. Each permutation has one fixed-coordinate dimension per
orbit (including fixed points). The intersection of the two relevant
fixed spaces sits inside the constants of the full cyclic trace.
This proves the planar power bound independent of any genus ansatz. -/
noncomputable section
open Finset Module
open scoped Classical
namespace AdS5CFT4.Localization.SurfaceWishart
open AdS5CFT4.Protected.ColorLoops

def fixed{n:ℕ}(p:Equiv.Perm (Fin n)):Submodule ℝ (Fin n→ℝ) where
  carrier:={u|∀i,u (p i)=u i}
  zero_mem':=by simp
  add_mem':=by intro u v U V i;exact congrArg₂ (·+·) (U i) (V i)
  smul_mem':=by intro a u U i;exact congrArg (a*·) (U i)
lemma same_const{n:ℕ}{p:Equiv.Perm (Fin n)}{u:Fin n→ℝ}(H:∀i,u (p i)=u i)
    {i j:Fin n}(E:p.SameCycle i j):u i=u j:=by
  obtain ⟨m,rfl⟩:=E.exists_nat_pow_eq
  clear E
  induction m with
  |zero=>rfl
  |succ m ih=>rw [pow_succ',Equiv.Perm.mul_apply,H];exact ih

def fixedEquiv{n:ℕ}(p:Equiv.Perm (Fin n)):fixed p≃ₗ[ℝ](Orbits p→ℝ) where
  toFun u:=Quotient.lift u.val (fun _ _ E↦same_const u.property E)
  invFun f:=⟨fun i↦f (Quotient.mk _ i),fun i↦congrArg f
    (Quotient.sound (show p.SameCycle (p i) i by simp;exact Equiv.Perm.SameCycle.rfl))⟩
  left_inv _:=rfl
  right_inv f:=funext (fun x↦Quotient.inductionOn x (fun _↦rfl))
  map_add' u v:=funext fun x↦Quotient.inductionOn x (fun _↦rfl)
  map_smul' a u:=funext fun x↦Quotient.inductionOn x (fun _↦rfl)

lemma fixed_dim{n:ℕ}(p:Equiv.Perm (Fin n)):finrank ℝ (fixed p)=cycles p:=by
  rw [(fixedEquiv p).finrank_eq,Module.finrank_pi_fintype]
  simp [cycles]

lemma rotate_connected{n:ℕ}(N:0<n)(i j:Fin n):(finRotate n).SameCycle i j:=by
  by_cases A:n=1
  · subst n
    rw [Subsingleton.elim i j]
  · obtain ⟨k,rfl⟩:∃k,n=k+2:=⟨n-2,by omega⟩
    exact isCycle_finRotate.sameCycle (by simp) (by simp)
lemma rotate_cycles{n:ℕ}(N:0<n):cycles (finRotate n)=1:=by
  let C:=Orbits (finRotate n)
  let i:Fin n:=⟨0,N⟩
  have S:Subsingleton C:=⟨fun a b↦Quotient.inductionOn₂ a b (fun x y↦Quotient.sound (rotate_connected N x y))⟩
  letI : Unique C:=⟨⟨Quotient.mk _ i⟩,fun a↦@Subsingleton.elim C S a (Quotient.mk _ i)⟩
  exact Fintype.card_unique

lemma inf_le{n:ℕ}(p:Equiv.Perm (Fin n)):fixed p⊓fixed (rowPerm n p)≤fixed (finRotate n):=by
  intro u H i
  have A:∀j,u (p j)=u j:=H.1
  have B:∀j,u (rowPerm n p j)=u j:=H.2
  have E:=B (finRotate n i)
  change u (p ((finRotate n).symm (finRotate n i)))=u (finRotate n i) at E
  rw [Equiv.symm_apply_apply] at E
  exact E.symm.trans (A i)
theorem planar_bound{n:ℕ}(N:0<n)(p:Equiv.Perm (Fin n)):
    cycles p+cycles (rowPerm n p)≤n+1:=by
  have A:=Submodule.finrank_sup_add_finrank_inf_eq (fixed p) (fixed (rowPerm n p))
  have B:=Submodule.finrank_le (fixed p⊔fixed (rowPerm n p))
  have C:=Submodule.finrank_mono (inf_le p)
  rw [fixed_dim,fixed_dim] at A
  simp only [Module.finrank_pi,Fintype.card_fin] at B
  rw [fixed_dim,rotate_cycles N] at C
  omega
#print axioms fixed_dim
#print axioms planar_bound
end AdS5CFT4.Localization.SurfaceWishart
