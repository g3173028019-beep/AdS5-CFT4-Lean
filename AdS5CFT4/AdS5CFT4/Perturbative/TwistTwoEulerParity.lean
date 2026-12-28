import AdS5CFT4.Perturbative.TwistTwoEulerDiagonals
/-! # Alternating Euler weight-three constant
Double even-index projection gives one-half of the unrestricted family.
Combining the row and antidiagonal readouts proves the actual alternating
Euler sum 5 ζ(3)/8, without a separate special-value theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwo
open Real Filter Finset
open scoped BigOperators Topology

theorem chi_even(n:ℕ):chi (2*n)= -1:=by
  unfold chi
  rw [pow_succ,pow_mul]
  norm_num
theorem chi_odd(n:ℕ):chi (2*n+1)=1:=by
  unfold chi
  rw [show 2*n+1+1=2*(n+1) by omega,pow_mul]
  norm_num
theorem cube_odd(n:ℕ):cube (2*n+1)=(1/8)*cube n:=by
  unfold cube pos
  push_cast
  field_simp (disch:=positivity) <;>ring

theorem parity_split (f:ℕ→ℝ) (S:Summable f):
    (∑'n,f n)=(∑'n,f (2*n))+(∑'n,f (2*n+1)):=by
  have E:Summable (fun n:ℕ=>f (2*n)):=S.comp_injective (i:=fun n:ℕ=>2*n)
    (fun a b h=>by dsimp at h;omega)
  have O:Summable (fun n:ℕ=>f (2*n+1)):=S.comp_injective (i:=fun n:ℕ=>2*n+1)
    (fun a b h=>by dsimp at h;omega)
  exact (tsum_even_add_odd E O).symm

theorem alternating_cube:(∑'n,chi n*cube n)= -(3/4)*Z 3:=by
  have T:Z 3=(∑'n,cube (2*n))+(1/8)*Z 3:=by
    change (∑'n,cube n)=_
    rw [parity_split cube cube_summable,tsum_congr cube_odd,tsum_mul_left]
    rfl
  have E(n:ℕ):chi (2*n)*cube (2*n)=(-1)*cube (2*n):=by rw [chi_even]
  have O(n:ℕ):chi (2*n+1)*cube (2*n+1)=(1/8)*cube n:=by rw [chi_odd,one_mul,cube_odd]
  rw [parity_split (fun n=>chi n*cube n) chi_cube_summable]
  change (∑'n,chi (2*n)*cube (2*n))+(∑'n,chi (2*n+1)*cube (2*n+1))=_
  rw [tsum_congr E,tsum_congr O,tsum_mul_left,tsum_mul_left]
  change (-1)*(∑'n,cube (2*n))+(1/8)*Z 3=_
  linarith

theorem symmetric_T(a b:ℕ→ℝ):T a b=T b a:=by
  unfold T
  rw [←(Equiv.prodComm ℕ ℕ).tsum_eq (fun p=>a p.1*b p.2*term p.1 p.2)]
  apply tsum_congr
  intro p
  unfold term
  simp only [Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap]
  ring

def proj (p:ℕ×ℕ):ℝ:=(1+chi p.1)*(1+chi p.2)*term p.1 p.2

theorem proj_summable:Summable proj:=by
  have A:=signed_summable one one one_abs one_abs
  have B:=signed_summable chi one chi_bound one_abs
  have C:=signed_summable one chi one_abs chi_bound
  have D:=signed_summable chi chi chi_bound chi_bound
  have H:=((A.add B).add C).add D
  exact H.congr (by intro p;unfold proj one;ring)

theorem proj_expand:(∑'p:ℕ×ℕ,proj p)=T one one+2*T chi one+T chi chi:=by
  have A:=signed_summable one one one_abs one_abs
  have B:=signed_summable chi one chi_bound one_abs
  have C:=signed_summable one chi one_abs chi_bound
  have D:=signed_summable chi chi chi_bound chi_bound
  have E:(∑'p:ℕ×ℕ,proj p)=(∑'p:ℕ×ℕ,(one p.1*one p.2*term p.1 p.2+
      chi p.1*one p.2*term p.1 p.2+one p.1*chi p.2*term p.1 p.2+
      chi p.1*chi p.2*term p.1 p.2)):=by
    apply tsum_congr
    intro p;unfold proj one;ring
  rw [E,((A.add B).add C).tsum_add D,(A.add B).tsum_add C,A.tsum_add B]
  change T one one+T chi one+T one chi+T chi chi=_
  rw [symmetric_T one chi]
  ring

theorem scaled_even (m n:ℕ):term (2*m+1) (2*n+1)=(1/8)*term m n:=by
  unfold term pos
  push_cast
  field_simp (disch:=positivity) <;>ring

def projRow(m:ℕ):ℝ:=∑'n:ℕ,proj (m,n)
theorem proj_row_even(m:ℕ):projRow (2*m)=0:=by unfold projRow proj;simp [chi_even]
theorem proj_odd_even(m n:ℕ):proj (2*m+1,2*n)=0:=by simp [proj,chi_even]
theorem proj_odd_odd(m n:ℕ):proj (2*m+1,2*n+1)=(1/2)*term m n:=by
  unfold proj
  simp [chi_odd,scaled_even]
  ring

theorem proj_row_odd(m:ℕ):projRow (2*m+1)=(1/2)*R m:=by
  unfold projRow
  rw [parity_split (fun n=>proj (2*m+1,n)) (proj_summable.prod_factor (2*m+1))]
  change (∑'n,proj (2*m+1,2*n))+(∑'n,proj (2*m+1,2*n+1))=_
  rw [tsum_congr (proj_odd_even m),tsum_congr (proj_odd_odd m),tsum_zero,zero_add,
    tsum_mul_left,(row_sum m).tsum_eq]
  rfl

theorem parity_proj:(∑'p:ℕ×ℕ,proj p)=(1/2)*T one one:=by
  have A:HasSum projRow (∑'p:ℕ×ℕ,proj p):=
    proj_summable.hasSum.prod_fiberwise (fun m=>(proj_summable.prod_factor m).hasSum)
  rw [←A.tsum_eq,parity_split projRow A.summable,tsum_congr proj_row_even,
    tsum_congr proj_row_odd,tsum_zero,zero_add,tsum_mul_left]
  have R0: (∑'n,R n)=T one one:=by simpa [one] using (row_readout one_abs).tsum_eq
  rw [R0]

theorem alternating_harmonic: (∑'n,chi n*R n)= -(5/8)*Z 3:=by
  have P:=parity_proj
  rw [proj_expand,T11_diagonal,alternating_cube,T00_total] at P
  rw [←(row_readout chi_bound).tsum_eq] at P
  linarith

end AdS5CFT4.Perturbative.TwistTwo
#print axioms AdS5CFT4.Perturbative.TwistTwo.alternating_harmonic
