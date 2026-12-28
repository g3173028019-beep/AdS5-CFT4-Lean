import AdS5CFT4.SUSY.ChargePrimaryMatrix

/-! # The bivariate projector isolates the actual 4d primary
x and y are the two independent CFT chiral coordinates with U=xy.
After removing the universal prefactors the physical long wave is a
literal antisymmetric product of the same chiral power series used by
the triangular inverse. A lone lower primary at any spin contributes
zero to every other extracted datum even though its raw Taylor jet
contains descendants arbitrarily high. -/
open Finset
namespace AdS5CFT4.SUSY.BlockJet
open PositiveBlock

noncomputable def chiral (i:ℕ)(x:ℝ):=x^i*series ((i:ℝ)+3) x

theorem chiral_series (i:ℕ){x:ℝ}(lo:0≤x)(hi:x<1):HasSum
    (fun j↦x^(i+j)*((gauss (i+3) j:ℚ):ℝ)) (chiral i x):=by
  have H:=(real_sum (h:=(i:ℝ)+3) (by positivity) lo hi).mul_left (x^i)
  apply H.congr_fun;intro j;rw [actual_gauss,pow_add];push_cast;ring

theorem physical (n l:ℕ){x y:ℝ}(X:0<x)(Y:0<y)(Q:x≠y):
    (x-y)*(x*y)^n*(realWave ((n:ℝ)+l+4) ((n:ℝ)+3) x y/(x*y)^(n+4))=
      chiral (n+l+1) x*chiral n y-chiral n x*chiral (n+l+1) y:=by
  unfold realWave chiral
  rw [show (n:ℝ)+l+4=((n+l+4:ℕ):ℝ) by push_cast;rfl,show (n:ℝ)+3=((n+3:ℕ):ℝ) by push_cast;rfl]
  simp only [Real.rpow_natCast]
  push_cast; simp only [mul_pow,pow_add]
  rw [show (n:ℝ)+l+1+3=n+l+4 by ring]
  field_simp [X.ne',Y.ne',sub_ne_zero.mpr Q] <;>ring

def basis (i a:ℕ):ℚ:=if i≤a then gauss (i+3) (a-i) else 0
def unit (i a:ℕ):ℚ:=if i=a then 1 else 0

theorem assembled (i a:ℕ):assemble (unit i) a=basis i a:=by
  unfold assemble unit basis
  rcases lt_trichotomy i a with L|L|L
  · rw [if_neg L.ne,zero_add,if_pos L.le]
    let k:Fin a:=⟨i,L⟩
    rw [sum_eq_single k]
    · simp [k]
    · intro b _ B;have H:i≠(b:ℕ):=fun e↦B (Fin.ext e.symm)
      rw [if_neg H,mul_zero]
    · simp
  · subst a;have Z (k:Fin i):i≠(k:ℕ):=by have:=k.isLt;omega
    simp [Z,gauss]
  · have Z (k:Fin a):i≠(k:ℕ):=by have:=k.isLt;omega
    simp [Z,L.not_ge,L.ne']

theorem solve_basis (i a:ℕ):solve (basis i) a=unit i a:=by
  rw [show basis i=assemble (unit i) by ext b;exact (assembled i b).symm,unique]

theorem solve_scale (c:ℚ)(f:ℕ→ℚ)(a:ℕ):solve (fun i↦c*f i) a=c*solve f a:=by
  have H:assemble (fun i↦c*solve f i)=(fun i↦c*f i):=by
    funext n;rw [←unmix f n];unfold assemble;rw [mul_add,mul_sum];congr 1
    apply sum_congr rfl;intro i _;ring
  rw [←H,unique]

theorem projects (i k a b:ℕ):extract (fun x y↦basis i x*basis k y) a b=unit i a*unit k b:=by
  unfold extract;simp_rw [solve_scale,solve_basis]
  rw [show (fun j↦basis i j*unit k b)=(fun j↦unit k b*basis i j) by funext;ring,
    solve_scale,solve_basis,mul_comm]

#print axioms physical
#print axioms projects
end AdS5CFT4.SUSY.BlockJet
