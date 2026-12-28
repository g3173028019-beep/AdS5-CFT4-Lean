import AdS5CFT4.Perturbative.SL2CyclicModeSupport
import Mathlib.Data.ZMod.Basic
/-! Exact occupation arrays on all nonzero Fourier modes. The
actual ZMod L exponents with vanishing zero mode are bijective to
ordinary finite-color-independent arrays on k=1,…,L−1. Degree and
cyclic charge are the true sums of those occupations. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Cyclic
open Finset Finsupp
set_option backward.isDefEq.respectTransparency false
variable {L:ℕ}[NeZero L]
def modeLabel(k:Fin (L-1)):ZMod L:=(k.val+1:ℕ)
theorem label_val (k:Fin (L-1)):(modeLabel k).val=k.val+1:=by
  unfold modeLabel
  apply ZMod.val_natCast_of_lt
  have :=k.isLt
  omega
theorem label_ne (k:Fin (L-1)):modeLabel k≠0:=by
  intro H
  have E:=label_val k
  rw [H,ZMod.val_zero] at E
  omega
theorem label_inj:Function.Injective (modeLabel (L:=L)):=by
  intro i j E
  apply Fin.ext
  have H:=congrArg ZMod.val E
  rw [label_val,label_val] at H
  omega
def labelIndex {z:ZMod L}(H:z≠0):Fin (L-1):=
  ⟨z.val-1,by
    have A:=ZMod.val_lt z
    have B:z.val≠0:=fun E=>H (ZMod.val_injective L (by simpa only [ZMod.val_zero] using E))
    omega⟩
theorem labelIndex_label(k:Fin (L-1)):labelIndex (label_ne k)=k:=by
  apply Fin.ext
  unfold labelIndex
  simp [label_val]
theorem label_labelIndex {z:ZMod L}(H:z≠0):modeLabel (labelIndex H)=z:=by
  apply ZMod.val_injective
  rw [label_val]
  change z.val-1+1=z.val
  have E:z.val≠0:=fun E=>H (ZMod.val_injective L (by simpa only [ZMod.val_zero] using E))
  omega
theorem label_image:(Finset.univ (α:=Fin (L-1))).image (modeLabel (L:=L))=
    (Finset.univ (α:=ZMod L)).erase 0:=by
  ext z
  constructor
  · intro H
    obtain ⟨k,_,rfl⟩:=mem_image.mp H
    exact mem_erase.mpr ⟨label_ne k,mem_univ _⟩
  · intro H
    have E: z≠0:=(mem_erase.mp H).1
    exact mem_image.mpr ⟨labelIndex E,mem_univ _,label_labelIndex E⟩

def occupancyFun(q:Fin (L-1)→ℕ)(z:ZMod L):ℕ:=
    if H:z=0 then 0 else q (labelIndex H)
def occupancy(q:Fin (L-1)→ℕ):ZMod L→₀ℕ:=Finsupp.equivFunOnFinite.symm (occupancyFun q)
theorem occ_zero(q:Fin (L-1)→ℕ):occupancy q (0:ZMod L)=0:=by simp [occupancy,occupancyFun]
theorem occ_label(q:Fin (L-1)→ℕ)(k:Fin (L-1)):occupancy q (modeLabel k)=q k:=by
  change occupancyFun q (modeLabel k)=q k
  rw [occupancyFun,dif_neg (label_ne k),labelIndex_label]
def occEquiv:(Fin (L-1)→ℕ)≃{e:ZMod L→₀ℕ//e 0=0} where
  toFun q:=⟨occupancy q,occ_zero q⟩
  invFun e:=fun k=>e.val (modeLabel k)
  left_inv q:=funext (occ_label q)
  right_inv:=by
    intro e
    apply Subtype.ext
    ext z
    by_cases H:z=0
    · subst z;rw [occ_zero,e.property]
    obtain ⟨k,_,K⟩:=mem_image.mp (show z∈(Finset.univ (α:=Fin (L-1))).image modeLabel by rw [label_image];exact mem_erase.mpr ⟨H,mem_univ _⟩)
    rw [←K,occ_label]

theorem sum_nonzero {M:Type*}[AddCommMonoid M](f:ZMod L→M)(F:f 0=0):
    (∑z:ZMod L,f z)=∑k:Fin (L-1),f (modeLabel k):=by
  rw [←add_sum_erase univ f (mem_univ 0),F,zero_add,←label_image,
    sum_image (fun _ _ _ _ E=>label_inj E)]
theorem occ_degree(q:Fin (L-1)→ℕ):
    (occupancy q).degree=∑k:Fin (L-1),q k:=by
  change (occupancy q).sum (fun _ v=>v)=_
  rw [Finsupp.sum_fintype _ _ (by simp),sum_nonzero (occupancy q) (occ_zero q)]
  apply sum_congr rfl
  intro k _
  exact occ_label q k

theorem occ_weight(q:Fin (L-1)→ℕ):
    weight L (occupancy q)=∑k:Fin (L-1),q k•modeLabel k:=by
  unfold weight
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rw [sum_nonzero (fun z:ZMod L=>occupancy q z•z) (by simp)]
  simp_rw [occ_label]
end AdS5CFT4.Perturbative.SL2.Cyclic
#print axioms AdS5CFT4.Perturbative.SL2.Cyclic.occEquiv
#print axioms AdS5CFT4.Perturbative.SL2.Cyclic.occ_weight
