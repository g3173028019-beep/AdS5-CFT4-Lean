import AdS5CFT4.SUSY.CompactMixedFiniteLength
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! Actual finite-dimensional center-free Gauss singlet length cut,
invariant under the literal finite-rank normal-ordered one-loop H.
Its kernel/range decomposition uses the original measured relation
orthogonality, not an arbitrary trace-coordinate inner product. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def gaussCut(N:ℕ):Submodule ℂ (Mix N):=⨅a:Fin N,⨅b:Fin N,LinearMap.ker (G a b)
def physicalCut(N l:ℕ):Submodule ℂ (Mix N):=
  lengthCut N l ⊓ (LinearMap.ker (ZB N) ⊓ (LinearMap.ker (ZF N) ⊓ gaussCut N))

lemma physicalCut_mem{N l:ℕ}{v:Mix N}:v∈physicalCut N l↔
    flavorLength N v=(l:ℂ) • v∧ZB N v=0∧ZF N v=0∧∀a b:Fin N,G a b v=0:=by
  simp only [physicalCut,Submodule.mem_inf,lengthCut_mem,LinearMap.mem_ker,gaussCut,Submodule.mem_iInf]

theorem actual_physical_cut_finite(N l:ℕ):FiniteDimensional ℂ (physicalCut N l):=by
  letI : FiniteDimensional ℂ (lengthCut N l):=actual_length_finite N l
  exact Submodule.finiteDimensional_of_le (show physicalCut N l ≤ lengthCut N l from inf_le_left)

lemma actual_length_H(N:ℕ):flavorLength N*H N=H N*flavorLength N:=by
  rw [←actual_flavorST,anti]
  calc
    _=S N*(flavorT N*H N)+flavorT N*(S N*H N):=by noncomm_ring
    _=S N*(H N*flavorT N)+flavorT N*(H N*S N):=by rw [actual_flavor_T_H,exact_S_H]
    _=(S N*H N)*flavorT N+(flavorT N*H N)*S N:=by simp only [mul_assoc]
    _=_:=by rw [actual_flavor_T_H,exact_S_H];noncomm_ring

theorem actual_physical_H_preserve{N l:ℕ}{v:Mix N}(h:v∈physicalCut N l):
    H N v∈physicalCut N l:=by
  rcases physicalCut_mem.mp h with ⟨hl,hb,hf,hg⟩
  obtain ⟨g,b,f⟩:=actual_SU_stable v hg hb hf
  refine physicalCut_mem.mpr ⟨?_,b,f,g⟩
  have K:=LinearMap.congr_fun (actual_length_H N) v
  change flavorLength N (H N v)=H N (flavorLength N v) at K
  rwa [hl,map_smul] at K

def physicalH(N l:ℕ):Module.End ℂ (physicalCut N l):=
  (H N).restrict fun _ h=>actual_physical_H_preserve h

lemma physicalH_read(N l:ℕ)(v:physicalCut N l):
    (physicalH N l v : Mix N)=H N v:=rfl

theorem physical_ker_range_disjoint{N:ℕ}(hN:0<N)(l:ℕ):
    Disjoint (LinearMap.ker (physicalH N l)) (LinearMap.range (physicalH N l)):=by
  apply Submodule.disjoint_def.mpr
  intro x hk hr
  have K:physicalH N l x=0:=LinearMap.mem_ker.mp hk
  obtain ⟨y,hy⟩:=hr
  have hh:H N (x:Mix N)=0:=congrArg Subtype.val K
  have hry:H N (y:Mix N)=(x:Mix N):=congrArg Subtype.val hy
  have hrel:(x:Mix N)∈relationSpan N:=by
    rw [←hry]
    exact actual_H_range_relation _
  exact Subtype.ext (actual_relation_no_harmonic hN hh hrel)

#print axioms actual_physical_cut_finite
#print axioms actual_physical_H_preserve
#print axioms physical_ker_range_disjoint
end AdS5CFT4.SUSY.CompactMixed
