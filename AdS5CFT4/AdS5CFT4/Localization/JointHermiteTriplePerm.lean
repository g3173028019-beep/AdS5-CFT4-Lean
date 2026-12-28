import AdS5CFT4.Localization.JointHermiteTripleChart
import Mathlib.GroupTheory.Perm.Finite
/-! Exact permutation support of marked rows. Every nontrivial
permutation on the remaining colors is killed by their true Hermite
Kronecker integrals. The surviving permutations are precisely a
permutation on the three marked labels, with its actual sign. -/
noncomputable section
open Finset
namespace AdS5CFT4.Localization.JointHermite3

def extension{N:ℕ}(f:Fin 3↪Fin N)(σ:Equiv.Perm (Fin 3)):Equiv.Perm (Fin N):=
  σ.viaFintypeEmbedding f

theorem extension_injective{N:ℕ}(f:Fin 3↪Fin N):Function.Injective (extension f):=by
  intro σ τ E
  apply Equiv.ext
  intro i
  exact f.injective (by simpa [extension] using congrArg (fun p:Equiv.Perm (Fin N)↦p (f i)) E)

theorem extension_apply{N:ℕ}(f:Fin 3↪Fin N)(σ:Equiv.Perm (Fin 3))(i:Fin 3):
    extension f σ (f i)=f (σ i):=Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _

theorem extension_outside{N:ℕ}(f:Fin 3↪Fin N)(σ:Equiv.Perm (Fin 3))(i:Fin N)(I:i∉Set.range f):
    extension f σ i=i:=Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ I

theorem extension_sign{N:ℕ}(f:Fin 3↪Fin N)(σ:Equiv.Perm (Fin 3)):
    (extension f σ).sign=σ.sign:=Equiv.Perm.viaFintypeEmbedding_sign _ _

theorem extension_surj_on{N:ℕ}(f:Fin 3↪Fin N)(τ:Equiv.Perm (Fin N))
    (H:∀i:Fin N,i∉Set.range f→τ i=i):
    ∃σ:Equiv.Perm (Fin 3),extension f σ=τ:=by
  classical
  have M:τ∈(Equiv.Perm.ofSubtype : Equiv.Perm (Set.range f)→*Equiv.Perm (Fin N)).range:=by
    apply Equiv.Perm.mem_range_ofSubtype_iff.mpr
    intro i I
    by_contra! J
    exact (Equiv.Perm.mem_supportFinset_iff.mp I) (H i J)
  obtain ⟨ρ,E⟩:=M
  let σ:=f.toEquivRange.permCongr.symm ρ
  refine ⟨σ,?_⟩
  rw [←E]
  unfold extension Equiv.Perm.viaFintypeEmbedding Equiv.Perm.extendDomain
  change (f.toEquivRange.permCongr σ).subtypeCongr (Equiv.refl _) = _
  rw [Equiv.apply_symm_apply]
  rfl

def partner{N:ℕ}(f:Fin 3↪Fin N)(p:Equiv.Perm (Fin N))(σ:Equiv.Perm (Fin 3)):Equiv.Perm (Fin N):=
  p*extension f σ

theorem partner_inj{N:ℕ}(f:Fin 3↪Fin N)(p:Equiv.Perm (Fin N)):Function.Injective (partner f p):=by
  intro σ τ E
  exact extension_injective f (mul_left_cancel E)

theorem partner_apply{N:ℕ}(f:Fin 3↪Fin N)(p:Equiv.Perm (Fin N))(σ:Equiv.Perm (Fin 3))(i:Fin 3):
    partner f p σ (f i)=p (f (σ i)):=by unfold partner;rw [Equiv.Perm.mul_apply,extension_apply]

theorem partner_outside{N:ℕ}(f:Fin 3↪Fin N)(p:Equiv.Perm (Fin N))(σ:Equiv.Perm (Fin 3))(i:Fin N)(I:i∉Set.range f):
    partner f p σ i=p i:=by unfold partner;rw [Equiv.Perm.mul_apply,extension_outside f σ i I]

theorem partner_eps{N:ℕ}(f:Fin 3↪Fin N)(p:Equiv.Perm (Fin N))(σ:Equiv.Perm (Fin 3)):
    eps p*eps (partner f p σ)=eps σ:=by
  have E:eps p*eps p=1:=by exact_mod_cast Int.isUnit_mul_self p.sign.isUnit
  have F:eps (partner f p σ)=eps p*eps σ:=by
    unfold eps partner
    rw [Equiv.Perm.sign_mul,extension_sign]
    push_cast
    rfl
  rw [F,←mul_assoc,E,one_mul]

theorem partner_surj_on{N:ℕ}(f:Fin 3↪Fin N)(p q:Equiv.Perm (Fin N))
    (H:∀i:Fin N,i∉Set.range f→q i=p i):∃σ:Equiv.Perm (Fin 3),q=partner f p σ:=by
  let τ:=p⁻¹*q
  have T:∀i:Fin N,i∉Set.range f→τ i=i:=by
    intro i I
    unfold τ
    rw [Equiv.Perm.mul_apply,H i I]
    exact p.symm_apply_apply i
  obtain ⟨σ,E⟩:=extension_surj_on f τ T
  refine ⟨σ,?_⟩
  unfold partner
  rw [E]
  unfold τ
  group

#print axioms partner_surj_on
#print axioms partner_eps
end AdS5CFT4.Localization.JointHermite3
