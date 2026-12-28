import AdS5CFT4.Localization.MixedColorTensorWard
import Mathlib.LinearAlgebra.Multilinear.Basic
/-! # Gauge-covariant color forms before polarization
Any raw covariant multilinear form becomes a true totally symmetric
invariant tensor by averaging all slot permutations. This is the
literal polarization of a trace polynomial, not a new color model.
Products on disjoint slots cover multi-trace forms without assuming
factorization of the final Wick contraction.
-/
noncomputable section
open Complex Finset Matrix
namespace AdS5CFT4.Localization.MixedColor

structure RawForm(N:ℕ)(ι:Type*)[Fintype ι][DecidableEq ι] where
  read:Tensor N ι
  gauge:∀A:M N,∀v:ι→M N,(∑k:ι,read (modify A k v))=0
  neutral:∀v:ι→M N,∀k:ι,read (Function.update v k 1)=0

variable{ι:Type*}[Fintype ι][DecidableEq ι]{N:ℕ}

def symAverage(R:RawForm N ι):Tensor N ι:=
  ((Fintype.card (Equiv.Perm ι):ℂ)⁻¹) • ∑e:Equiv.Perm ι,R.read.domDomCongr e

theorem symAverage_apply(R:RawForm N ι)(v:ι→M N):
    symAverage R v=(Fintype.card (Equiv.Perm ι):ℂ)⁻¹*∑e:Equiv.Perm ι,R.read (v ∘ e):=by
  simp [symAverage,MultilinearMap.domDomCongr,Function.comp_def]

theorem symAverage_symm(R:RawForm N ι)(e:Equiv.Perm ι)(v:ι→M N):
    symAverage R (v ∘ e)=symAverage R v:=by
  simp only [symAverage_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft e) (fun σ:Equiv.Perm ι↦R.read (v ∘ σ))

theorem symAverage_gauge(R:RawForm N ι)(A:M N)(v:ι→M N):
    ∑k:ι,symAverage R (modify A k v)=0:=by
  simp_rw [symAverage_apply,←mul_sum]
  rw [sum_comm]
  have H(e:Equiv.Perm ι):(∑k:ι,R.read (modify A k v ∘ e))=0:=by
    have E(k:ι):modify A k v ∘ e=modify A (e.symm k) (v ∘ e):=by
      rw [modify_comp,e.apply_symm_apply]
    simp_rw [E]
    rw [Equiv.sum_comp e.symm (fun k↦R.read (modify A k (v∘e))),R.gauge]
  simp_rw [H]
  simp

theorem update_reindex{α:Type*}(v:ι→α)(e:Equiv.Perm ι)(k:ι)(a:α):
    Function.update v k a ∘ e=Function.update (v ∘ e) (e.symm k) a:=by
  funext j
  by_cases H:j=e.symm k
  · subst j
    simp [Function.comp_def]
  · have J:e j≠k:=by intro E;exact H (e.eq_symm_apply.mpr E)
    simp [Function.comp_def,H,J]

theorem symAverage_neutral(R:RawForm N ι)(v:ι→M N)(k:ι):
    symAverage R (Function.update v k 1)=0:=by
  simp_rw [symAverage_apply,update_reindex,R.neutral]
  simp

def symmetrized(R:RawForm N ι):Form N ι where
  read:=symAverage R
  symm:=symAverage_symm R
  gauge:=symAverage_gauge R
  neutral:=symAverage_neutral R

variable{κ:Type*}[Fintype κ][DecidableEq κ][DecidableEq (ι⊕κ)]

theorem update_left(v:ι⊕κ→M N)(i:ι)(A:M N):
    Function.update v (Sum.inl i) A ∘ Sum.inl=Function.update (v ∘ Sum.inl) i A :=by
  funext j
  by_cases H:j=i <;> simp [Function.comp_def,H]
theorem update_left_other(v:ι⊕κ→M N)(i:ι)(A:M N):
    Function.update v (Sum.inl i) A ∘ Sum.inr=v ∘ Sum.inr:=by
  funext j
  simp [Function.comp_def]
theorem update_right(v:ι⊕κ→M N)(i:κ)(A:M N):
    Function.update v (Sum.inr i) A ∘ Sum.inr=Function.update (v ∘ Sum.inr) i A :=by
  funext j
  by_cases H:j=i <;> simp [Function.comp_def,H]
theorem update_right_other(v:ι⊕κ→M N)(i:κ)(A:M N):
    Function.update v (Sum.inr i) A ∘ Sum.inl=v ∘ Sum.inl:=by
  funext j
  simp [Function.comp_def]

def disjointTensor(R:RawForm N ι)(S:RawForm N κ):Tensor N (ι⊕κ) where
  toFun v:=R.read (v ∘ Sum.inl)*S.read (v ∘ Sum.inr)
  map_update_add' v i a b:=by
    cases i with
    | inl i => simp only [update_left,update_left_other,R.read.map_update_add,add_mul]
    | inr i => simp only [update_right,update_right_other,S.read.map_update_add,mul_add]
  map_update_smul' v i c a:=by
    cases i with
    | inl i =>
      simp only [update_left,update_left_other,R.read.map_update_smul,smul_eq_mul,mul_assoc,RingHom.id_apply]
    | inr i =>
      simp only [update_right,update_right_other,S.read.map_update_smul,smul_eq_mul,RingHom.id_apply]
      ring

theorem disjoint_apply(R:RawForm N ι)(S:RawForm N κ)(v:ι⊕κ→M N):
    disjointTensor R S v=R.read (v∘Sum.inl)*S.read (v∘Sum.inr):=rfl

def disjointForm(R:RawForm N ι)(S:RawForm N κ):RawForm N (ι⊕κ) where
  read:=disjointTensor R S
  gauge:=by
    intro A v
    simp only [Fintype.sum_sum_type,disjoint_apply,modify,update_left,update_left_other,update_right,update_right_other]
    change (∑i:ι,R.read (modify A i (v∘Sum.inl))*S.read (v∘Sum.inr))+
      ∑j:κ,R.read (v∘Sum.inl)*S.read (modify A j (v∘Sum.inr))=0
    rw [←sum_mul,←mul_sum,R.gauge,S.gauge,zero_mul,mul_zero,add_zero]
  neutral:=by
    intro v k
    cases k with
    | inl i => simp [disjoint_apply,update_left,update_left_other,R.neutral]
    | inr j => simp [disjoint_apply,update_right,update_right_other,S.neutral]

#print axioms symmetrized
#print axioms disjointForm
end AdS5CFT4.Localization.MixedColor
