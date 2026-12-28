import AdS5CFT4.Localization.SchurGrandAbsolute
/-! Exactly extract the normalized Schur index coefficient of
the grand theta function. Finite polynomial coefficients and
absolute double summability are independent of the known
final correction series (BDF Eq.21). This is an actual real
power-series extraction, not a complex contour-at-infinity
expansion of arccosh. -/
noncomputable section
open Polynomial Real Filter Finset
namespace AdS5CFT4.Localization.SchurGrand

def binomWeight(N n:ℕ):ℝ:=
    ((N+n).choose n:ℝ)+((N+n-1).choose (n-1):ℝ)*(if n=0 then 0 else 1)
def correction(q:ℝ)(N n:ℕ):ℝ:=
    (-1:ℝ)^n*binomWeight N n*q^(n*N+n^2)

lemma column_abs{u:ℝ}(U:0<u)(U1:u<1)(j:ℕ):
    Summable (fun l:ℕ=>|u^(l^2)*(modePoly l).coeff j|):=by
  have S:=absolute_table U U1 (by norm_num:|(1:ℝ)|≤1)
  have I:Function.Injective (fun l:ℕ=>(l,j)):=fun _ _ E=>congrArg Prod.fst E
  have H:=S.comp_injective I
  simpa [term,Function.comp_def] using H

theorem coeff_sum_abs{u:ℝ}(U:0<u)(U1:u<1):
    Summable (fun j:ℕ=>|thetaCoeff u j|):=by
  let E:ℕ×ℕ≃ℕ×ℕ:=Equiv.prodComm ℕ ℕ
  have S:=absolute_table U U1 (by norm_num:|(1:ℝ)|≤1)
  have A:Summable (fun z:ℕ×ℕ=>|u^(z.2^2)*(modePoly z.2).coeff z.1|):=by
    apply (S.comp_injective E.injective).congr
    intro z
    change |term u 1 (E z)|=_
    simp [E,term]
  have B:Summable (fun j:ℕ=>∑'l:ℕ,|u^(l^2)*(modePoly l).coeff j|):=
    ((summable_prod_of_nonneg (fun z:ℕ×ℕ=>abs_nonneg (u^(z.2^2)*(modePoly z.2).coeff z.1))).mp A).2
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun j=>?_) B
  unfold thetaCoeff
  have I:Summable (fun l:ℕ=>‖u^(l^2)*(modePoly l).coeff j‖):=by
    simpa only [Real.norm_eq_abs] using column_abs U U1 j
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm I

theorem coeff_even{u:ℝ}(U:0<u)(U1:u<1){N:ℕ}(NN:0<N):
    thetaCoeff u N=∑'n:ℕ,u^((N+2*n)^2)*(-1:ℝ)^n*binomWeight N n:=by
  let f:ℕ→ℝ:=fun l=>u^(l^2)*(modePoly l).coeff N
  have S:Summable f:=Summable.of_norm (by simpa [f,Real.norm_eq_abs] using column_abs U U1 N)
  have shift:thetaCoeff u N=∑'n:ℕ,f (n+N):=by
    have H:=S.sum_add_tsum_nat_add N
    have Z:(∑l∈range N,f l)=0:=by
      apply sum_eq_zero;intro l L
      simp [f,mode_excess l N (mem_range.mp L)]
    rw [Z,zero_add] at H
    exact H.symm
  rw [shift]
  let g:ℕ→ℝ:=fun l=>f (l+N)
  have G:Summable g:=(summable_nat_add_iff N).mpr S
  change (∑'n:ℕ,g n)=_
  have A:Summable (fun n:ℕ=>g (2*n)):=G.comp_injective (fun _ _ H=>by omega)
  have B:Summable (fun n:ℕ=>g (2*n+1)):=G.comp_injective (fun _ _ H=>by omega)
  rw [←tsum_even_add_odd A B]
  have Z(n:ℕ):g (2*n+1)=0:=by
    unfold g f
    rw [show 2*n+1+N=N+2*n+1 by omega]
    have Q:modePoly (N+2*n+1)=P (N+2*n+1):=rfl
    rw [Q,P_odd,mul_zero]
  simp_rw [Z,tsum_zero,add_zero]
  apply tsum_congr;intro n
  unfold g f
  rw [show 2*n+N=N+2*n by omega]
  have Pm:modePoly (N+2*n)=P (N+2*n):=by cases N with
    | zero=>omega
    | succ N=>rw [show N+1+2*n=(N+2*n)+1 by omega,modePoly]
  rw [Pm,P_even N n NN]
  unfold binomWeight
  ring

theorem correction_summable{u:ℝ}(U:0<u)(U1:u<1){N:ℕ}(NN:0<N):
    Summable (fun n=>|correction (u^4) N n|):=by
  let g(n:ℕ):ℝ:=|u^((N+2*n)^2)*(modePoly (N+2*n)).coeff N|
  have I:Function.Injective (fun n:ℕ=>N+2*n):=by
    intro a b H;change N+2*a=N+2*b at H;omega
  have S:Summable g:=(column_abs U U1 N).comp_injective I
  have E(n:ℕ):g n=u^(N^2)*|correction (u^4) N n|:=by
    unfold g correction
    have Pm:modePoly (N+2*n)=P (N+2*n):=by cases N with
      | zero=>omega
      | succ N=>rw [show N+1+2*n=(N+2*n)+1 by omega,modePoly]
    rw [Pm,P_even N n NN,show (N+2*n)^2=N^2+4*(n*N+n^2) by ring,pow_add,pow_mul]
    unfold binomWeight
    simp only [abs_mul,abs_of_pos (pow_pos U _),abs_of_pos (pow_pos (pow_pos U 4) _)]
    ring

  have H:Summable (fun n=>u^(N^2)*|correction (u^4) N n|):=S.congr E
  exact (summable_mul_left_iff (pow_ne_zero _ U.ne')).mp H

theorem actual_correction{u:ℝ}(U:0<u)(U1:u<1){N:ℕ}(NN:0<N):
    thetaCoeff u N/u^(N^2)=∑'n:ℕ,correction (u^4) N n:=by
  rw [coeff_even U U1 NN]
  have E(n:ℕ):u^((N+2*n)^2)*(-1:ℝ)^n*binomWeight N n=u^(N^2)*correction (u^4) N n:=by
    rw [show (N+2*n)^2=N^2+4*(n*N+n^2) by ring,pow_add,pow_mul]
    unfold correction
    ring
  simp_rw [E]
  rw [tsum_mul_left]
  field_simp [pow_ne_zero _ U.ne']

#print axioms coeff_sum_abs
#print axioms correction_summable
#print axioms actual_correction
end AdS5CFT4.Localization.SchurGrand
