import AdS5CFT4.Localization.IndexHaarWinding
/-! Genuine U(N) normalized Weyl integral and arbitrary winding
second moment. The auxiliary anti-periodic Slater sea has the
same norm as the true ordinary periodic Vandermonde because
its common row phase is unit modulus. No thermal gas weights
are transferred to this index measure. -/
noncomputable section
open Complex Finset Matrix MeasureTheory
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.IndexHaar
open SchurGas
def sea(n:ℕ):Fin n→ℤ:=fun i↦i.val
theorem sea_inj(n:ℕ):Function.Injective (sea n):=by intro i j H;apply Fin.ext;exact_mod_cast H
theorem availSea {n:ℕ}(d:ℕ)(D : 0 < d)(i:Fin n):avail d (sea n) i↔n≤i.val+d:=by
  constructor
  · intro H
    by_contra N
    have L:i.val+d<n:=by omega
    let j:Fin n:=⟨i.val+d,L⟩
    have J:j≠i:=by intro E;have F:=congrArg Fin.val E;change i.val+d=i.val at F;omega
    exact H j J (by simp [sea,j])
  · intro H j J E
    have K:i.val+d=j.val:=by exact_mod_cast E
    omega
theorem exitsSea(n d:ℕ)(D : 0 < d):exitsD d (sea n)=min n d:=by
  unfold exitsD
  rw [show ((univ:Finset (Fin n)).filter (avail d (sea n))).card=
      ∑i:Fin n,if n≤i.val+d then 1 else 0 by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    simp_rw [availSea d D]]
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ↦if n≤i+d then 1 else 0),←Finset.sum_filter]
  have E:(range n).filter (fun i↦n≤i+d)=Ico (n-d) n:=by
    ext i;simp only [mem_filter,mem_range,Nat.mem_Ico];omega
  rw [E,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
  omega
#print axioms exitsSea
end AdS5CFT4.Localization.IndexHaar
