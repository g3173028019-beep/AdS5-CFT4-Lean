import AdS5CFT4.Perturbative.BMNFreeBlockWiring

/-! A conjugacy of two actual daughter rotations which
preserves the unique impurity anchor preserves the
length and every ordered site of that anchored cycle.
This is independent of the relative length of the other
cycle, so equal-length daughters do not produce a
spurious additional vacuum/impurity interchange. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Equiv Equiv.Perm
open scoped Classical

variable {a b c d:ℕ}

theorem transport_power (e:DaughterSites a b≃DaughterSites c d)
    (H:e.permCongr (daughterRotation a b)=daughterRotation c d)(k:ℕ)
    (x:DaughterSites a b):
    e ((daughterRotation a b^k) x)=(daughterRotation c d^k) (e x):=by
  have E:e.permCongr (daughterRotation a b^k)=daughterRotation c d^k:=by
    induction k with
    | zero=>ext y;simp [Equiv.permCongr_def]
    | succ k ih=>rw [pow_succ,Equiv.permCongr_mul,ih,H,pow_succ]
  have W:=congrArg (fun q:Equiv.Perm (DaughterSites c d)=>q (e x)) E
  simpa [Equiv.permCongr_def] using W

theorem transported_left (e:DaughterSites a b≃DaughterSites c d)
    (H:e.permCongr (daughterRotation a b)=daughterRotation c d)
    (Z:e (Sum.inl 0)=Sum.inl 0)(i:Fin (a+1)):
    ∃j:Fin (c+1),e (Sum.inl i)=Sum.inl j:=by
  have W:=transport_power e H i.val (Sum.inl 0)
  rw [rotate_left_zero,Z,daughter_pow,Equiv.sumCongr_apply] at W
  exact ⟨(finRotate (c+1)^i.val) 0,W⟩

theorem anchored_size_le (e:DaughterSites a b≃DaughterSites c d)
    (H:e.permCongr (daughterRotation a b)=daughterRotation c d)
    (Z:e (Sum.inl 0)=Sum.inl 0):a≤c:=by
  let f:Fin (a+1)→Fin (c+1):=fun i=>Classical.choose (transported_left e H Z i)
  have F:Function.Injective f:=by
    intro i j E
    apply Sum.inl.inj
    apply e.injective
    rw [Classical.choose_spec (transported_left e H Z i),
      Classical.choose_spec (transported_left e H Z j)]
    exact congrArg Sum.inl E
  have D:=Fintype.card_le_of_injective f F
  simp only [Fintype.card_fin] at D
  omega

theorem anchored_sizes (e:DaughterSites a b≃DaughterSites c d)
    (H:e.permCongr (daughterRotation a b)=daughterRotation c d)
    (Z:e (Sum.inl 0)=Sum.inl 0):a=c ∧ b=d:=by
  have H':e.symm.permCongr (daughterRotation c d)=daughterRotation a b:=by
    rw [←H]
    ext y;simp [Equiv.permCongr_def]
  have Z':e.symm (Sum.inl 0)=Sum.inl 0:=by rw [←Z,e.symm_apply_apply]
  have A:=anchored_size_le e H Z
  have C:=anchored_size_le e.symm H' Z'
  have Q:=Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin] at Q
  omega

theorem anchored_order (e:DaughterSites a b≃DaughterSites a b)
    (H:e.permCongr (daughterRotation a b)=daughterRotation a b)
    (Z:e (Sum.inl 0)=Sum.inl 0)(i:Fin (a+1)):
    e (Sum.inl i)=Sum.inl i:=by
  have W:=transport_power e H i.val (Sum.inl 0)
  rwa [rotate_left_zero,Z,rotate_left_zero] at W

#print axioms anchored_sizes
#print axioms anchored_order
end AdS5CFT4.Perturbative.BMNFreeSplit
