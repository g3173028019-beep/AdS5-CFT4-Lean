import Mathlib
/-! # Actual minuscule Macdonald boundary line difference operators
Ruiliang Li arXiv:2606.16660 §4–5, D₁ and D_N⁻¹D_{N−1}. These
operators are rational difference operators on the first N coordinates,
with any field-valued test function. At poles the formulas are totalized;
physical evaluations are only at regular configurations. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.MacdonaldLine
variable {K:Type*} [Field K]
abbrev Config(K:Type*):=ℕ→K
abbrev Obs(K:Type*):=Config K→K
def shift(q:K)(i:ℕ)(x:Config K):Config K:=fun j↦if j=i then q*x j else x j
def plusCoef(N:ℕ)(t:K)(x:Config K)(i:ℕ):K:=
  ∏j∈(range N).erase i,(t*x i-x j)/(x i-x j)
def minusCoef(N:ℕ)(t:K)(x:Config K)(i:ℕ):K:=
  ∏j∈(range N).erase i,(x j-t⁻¹*x i)/(x j-x i)
def Hplus(N:ℕ)(q t:K)(f:Obs K):Obs K:=fun x↦
  ∑i∈range N,plusCoef N t x i*f (shift q i x)
def Hminus(N:ℕ)(q t:K)(f:Obs K):Obs K:=fun x↦
  ∑i∈range N,minusCoef N t x i*f (shift q⁻¹ i x)
def Wilson(N:ℕ)(x:Config K):K:=∑i∈range N,x i
def detW(N:ℕ)(x:Config K):K:=∏i∈range N,x i
theorem shift_self(q:K)(i:ℕ)(x:Config K):shift q i x i=q*x i:=by simp [shift]
theorem shift_other(q:K){i j:ℕ}(h:j≠i)(x:Config K):shift q i x j=x j:=by simp [shift,h]
theorem shift_mul(q r:K)(i:ℕ)(x:Config K):shift q i (shift r i x)=shift (q*r) i x:=by
  funext j;by_cases H:j=i <;> simp [shift,H,mul_assoc]
theorem shift_comm(q r:K){i j:ℕ}(h:i≠j)(x:Config K):
    shift q i (shift r j x)=shift r j (shift q i x):=by
  funext k;by_cases I:k=i <;> by_cases J:k=j <;> simp_all [shift]
theorem shift_inverse{q:K}(hq:q≠0)(i:ℕ)(x:Config K):shift q⁻¹ i (shift q i x)=x:=by
  rw [shift_mul,inv_mul_cancel₀ hq]
  funext j;simp [shift]
theorem plus_shift_Wilson(N:ℕ)(q:K)(x:Config K){i:ℕ}(hi:i∈range N):
    Wilson N (shift q i x)=Wilson N x+(q-1)*x i:=by
  unfold Wilson
  rw [←sum_erase_add _ _ hi,←sum_erase_add _ (fun j↦x j) hi]
  have E:∑ j∈(range N).erase i,shift q i x j=∑ j∈(range N).erase i,x j:=by
    apply sum_congr rfl;intro j hj
    rw [shift_other q (ne_of_mem_erase hj)]
  rw [E,shift_self];ring
theorem det_shift(N:ℕ)(q:K)(x:Config K){i:ℕ}(hi:i∈range N):
    detW N (shift q i x)=q*detW N x:=by
  unfold detW
  rw [←prod_erase_mul _ _ hi,←prod_erase_mul _ (fun j↦x j) hi]
  have E:∏ j∈(range N).erase i,shift q i x j=∏ j∈(range N).erase i,x j:=by
    apply prod_congr rfl;intro j hj
    rw [shift_other q (ne_of_mem_erase hj)]
  rw [E,shift_self];ring
theorem plus_commutator(N:ℕ)(q t:K)(x:Config K)(f:Obs K):
    Hplus N q t (fun y↦Wilson N y*f y) x-Wilson N x*Hplus N q t f x=
      (q-1)*∑i∈range N,x i*plusCoef N t x i*f (shift q i x):=by
  unfold Hplus
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro i hi
  dsimp only
  rw [plus_shift_Wilson N q x hi];ring
theorem minus_commutator(N:ℕ)(q t:K)(x:Config K)(f:Obs K):
    Hminus N q t (fun y↦Wilson N y*f y) x-Wilson N x*Hminus N q t f x=
      (q⁻¹-1)*∑i∈range N,x i*minusCoef N t x i*f (shift q⁻¹ i x):=by
  unfold Hminus
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro i hi
  dsimp only
  rw [plus_shift_Wilson N q⁻¹ x hi];ring
theorem neutral_product(N:ℕ)(q t:K)(x:Config K)(f:Obs K):
    Hplus N q t (Hminus N q t f) x=
      ∑i∈range N,∑j∈range N,plusCoef N t x i*minusCoef N t (shift q i x) j*
        f (shift q⁻¹ j (shift q i x)):=by
  unfold Hplus Hminus
  apply sum_congr rfl;intro i _
  rw [mul_sum]
  apply sum_congr rfl;intro j _
  ring
theorem neutral_det(N:ℕ){q:K}(hq:q≠0)(x:Config K){i j:ℕ}
    (hi:i∈range N)(hj:j∈range N):detW N (shift q⁻¹ j (shift q i x))=detW N x:=by
  rw [det_shift N q⁻¹ _ hj,det_shift N q _ hi,←mul_assoc,inv_mul_cancel₀ hq,one_mul]
/-- True product commutes with determinant multiplication, not single magnetic lines. -/
theorem neutral_det_commute(N:ℕ){q:K}(hq:q≠0)(t:K)(x:Config K)(f:Obs K):
    Hplus N q t (Hminus N q t (fun y↦detW N y*f y)) x=
      detW N x*Hplus N q t (Hminus N q t f) x:=by
  rw [neutral_product,neutral_product,mul_sum]
  apply sum_congr rfl;intro i hi
  rw [mul_sum]
  apply sum_congr rfl;intro j hj
  rw [neutral_det N hq x hi hj];ring
def zeroShift(N:ℕ)(q t:K)(x:Config K):K:=
  ∑i∈range N,plusCoef N t x i*minusCoef N t (shift q i x) i
theorem diagonal_shift(N:ℕ){q:K}(hq:q≠0)(t:K)(x:Config K)(f:Obs K):
    ∑i∈range N,plusCoef N t x i*minusCoef N t (shift q i x) i*
      f (shift q⁻¹ i (shift q i x))=zeroShift N q t x*f x:=by
  rw [zeroShift,sum_mul]
  apply sum_congr rfl;intro i _
  rw [shift_inverse hq]
#print axioms plus_commutator
#print axioms neutral_det_commute
#print axioms diagonal_shift
end AdS5CFT4.Localization.MacdonaldLine
