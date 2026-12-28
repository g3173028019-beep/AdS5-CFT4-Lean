import AdS5CFT4.Perturbative.XXXTwoLoopChargePatch

/-! Real finite periodic overlap supports. Disjoint adjacent swaps
commute as maps of every full spin configuration. Relative overlap
sets on ZMod L are the exact integer-offset bands, without assuming
an infinite chain or silently dropping the periodic seam. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.TwoLoopOdd
open Finset

theorem disjoint_swap {T:Type*}[DecidableEq T]{a b c d:T}
    (AC:a≠c)(AD:a≠d)(BC:b≠c)(BD:b≠d)(z:T):
    Equiv.swap a b (Equiv.swap c d z)=Equiv.swap c d (Equiv.swap a b z):=by
  by_cases A:z=a
  · subst z
    rw [Equiv.swap_apply_of_ne_of_ne AC AD,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne BC BD]
  by_cases B:z=b
  · subst z
    rw [Equiv.swap_apply_of_ne_of_ne BC BD,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne AC AD]
  by_cases C:z=c
  · subst z
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne AD.symm BD.symm,
      Equiv.swap_apply_of_ne_of_ne AC.symm BC.symm,Equiv.swap_apply_left]
  by_cases D:z=d
  · subst z
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne AC.symm BC.symm,
      Equiv.swap_apply_of_ne_of_ne AD.symm BD.symm,Equiv.swap_apply_right]
  simp [Equiv.swap_apply_of_ne_of_ne A B,Equiv.swap_apply_of_ne_of_ne C D]

theorem globalP_disjoint {L:ℕ}(i j:ZMod L)
    (H0:i≠j)(H1:i≠j+1)(H2:i+1≠j):
    Commute (globalP i) (globalP j):=by
  have H3:i+1≠j+1:=fun E=>H0 (add_right_cancel E)
  change globalP i*globalP j=globalP j*globalP i
  apply LinearMap.ext
  intro f
  funext x
  change f (globalSwap j (globalSwap i x))=f (globalSwap i (globalSwap j x))
  congr 1
  funext z
  unfold globalSwap
  simp only [Function.comp_apply]
  rw [disjoint_swap H0 H1 H2 H3]

def overlapBand(L a b:ℕ):Finset (ZMod L):=
   (range (a+b+1)).image (fun k:ℕ=>(k:ZMod L)-(b:ZMod L))

theorem overlap_mem {L a b:ℕ}{r:ℤ}{d:ZMod L}(Lo: -(b:ℤ)≤r)(Hi:r≤(a:ℤ))
    (E:d=(r:ZMod L)):d∈overlapBand L a b:=by
  let j:ℕ:=(r+b).toNat
  have J:(j:ℤ)=r+b:=Int.toNat_of_nonneg (by omega)
  have M:j<a+b+1:=by omega
  have F:=congrArg (fun t:ℤ=>(t:ZMod L)) J
  push_cast at F
  unfold overlapBand
  apply Finset.mem_image.mpr
  refine ⟨j,mem_range.mpr M,?_⟩
  rw [F,E]
  ring

theorem outside_band_commute {L a b:ℕ}(i d:ZMod L)
    (D:d∉overlapBand L a b){r s:ℕ}(R:r<a)(S:s<b):
    Commute (globalP (i+(r:ZMod L))) (globalP (i+d+(s:ZMod L))):=by
  apply globalP_disjoint
  · intro E
    apply D
    apply overlap_mem (r:=(r:ℤ)-(s:ℤ)) (by omega) (by omega)
    push_cast
    calc
      _=(i+d+(s:ZMod L))-i-(s:ZMod L):=by abel
      _=_:=by rw [←E];abel
  · intro E
    apply D
    apply overlap_mem (r:=(r:ℤ)-(s:ℤ)-1) (by omega) (by omega)
    push_cast
    calc
      _=(i+d+(s:ZMod L)+1)-i-s-1:=by abel
      _=_:=by rw [←E];abel
  · intro E
    apply D
    apply overlap_mem (r:=(r:ℤ)+1-(s:ℤ)) (by omega) (by omega)
    push_cast
    calc
      _=(i+d+(s:ZMod L))-i-s:=by abel
      _=_:=by rw [←E];abel

theorem overlap_sum {L a b:ℕ}[NeZero L]{R:Type*}[AddCommMonoid R]
    (N:a+b+1≤L)(f:ZMod L→R):
    (∑d∈overlapBand L a b,f d)=∑k∈range (a+b+1),f ((k:ZMod L)-(b:ZMod L)):=by
  unfold overlapBand
  rw [Finset.sum_image]
  intro x X y Y E
  have H:((x:ℕ):ZMod L)=((y:ℕ):ZMod L):=by
    have J:=congrArg (fun z:ZMod L=>z+(b:ZMod L)) E
    simpa only [sub_add_cancel] using J
  have G:=congrArg ZMod.val H
  rw [ZMod.val_natCast,ZMod.val_natCast,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp X) N),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp Y) N)] at G
  exact G

#print axioms outside_band_commute
#print axioms overlap_sum
end AdS5CFT4.Perturbative.XXX.TwoLoopOdd
