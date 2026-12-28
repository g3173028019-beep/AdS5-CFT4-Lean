import AdS5CFT4.Perturbative.DefectTwoMagnonOverlap

/-! Closed all-even-length two-magnon coefficient for the actual
spin-1/2 Nahm matrices. Source 1506.06958 Eq. (4.13), with
wave normalization fixed by the coordinate Bethe phase in Eq. (3.4).
The color trace of a path with two impurity flips alternates by its
gap parity. The resulting geometric series can be summed at the
actual periodic Bethe momenta, not at unrestricted momenta. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTwoMagnon
open Finset Complex
open AdS5CFT4.Perturbative.BMN.TwoLoop (modeF phase_pow)
open AdS5CFT4.Perturbative.BetheTwo (siteNorm true_periodic_norm)
set_option backward.isDefEq.respectTransparency false

theorem even_gap_trace(m r:ℕ)(R:r≤2*m):
    gapTrace 2 r (2*m-r)=(1/2:ℂ)^(2*m+1)*(-1:ℂ)^r:=by
  let s:=2*m-r
  have H:r+s=2*m:=by dsimp [s];omega
  have H':s+r=2*m:=by omega
  have U:(-1:ℂ)^(2*m)=1:=by rw [pow_mul];norm_num
  have V:(-1:ℂ)^s=(-1:ℂ)^r:=by
    apply mul_right_cancel₀ (pow_ne_zero r (by norm_num : (-1:ℂ)≠0))
    rw [←pow_add,←pow_add,H',U]
    rw [show r+r=2*r by omega,pow_mul]
    norm_num
  rw [two_color_trace]
  change (1/4:ℂ)*((-(1/2:ℂ))^r*(1/2:ℂ)^s+(1/2:ℂ)^r*(-(1/2:ℂ))^s)=_
  rw [show -(1/2:ℂ)=(-1)*(1/2) by ring,mul_pow,mul_pow,V]
  calc
    _=(1/2:ℂ)*(-1:ℂ)^r*((1/2:ℂ)^r*(1/2:ℂ)^s):=by ring
    _=_:=by rw [←pow_add,H,pow_succ];ring

theorem alternating_geom(m:ℕ)(z:ℂ)(P:z^(2*m+1)=1)(NZ:z≠-1):
    ∑r ∈ range (2*m+1),(-z)^r=2/(1+z):=by
  have H:(-z)^(2*m+1)=(-1:ℂ):=by
    rw [neg_pow,pow_succ (-1:ℂ),pow_mul,P]
    norm_num
  have T:=geom_sum_mul_neg (-z) (2*m+1)
  rw [H] at T
  have N:1+z≠0:=by
    intro E
    apply NZ
    linear_combination E
  apply (eq_div_iff N).2
  linear_combination T

theorem alternating_wave(m:ℕ)(z:ℂ)(Z:z≠0)(P:z^(2*m+1)=1)(NZ:z≠-1):
    ∑r:Fin (2*m+1),(-1:ℂ)^(r:ℕ)*modeF z r=4/(1+z):=by
  rw [Fin.sum_univ_eq_sum_range (fun r:ℕ=>(-1:ℂ)^r*modeF z r) (2*m+1)]
  simp_rw [phase_pow Z,mul_add,←mul_assoc,←mul_pow,neg_one_mul]
  rw [sum_add_distrib,←sum_mul,alternating_geom m z P NZ]
  have Pinv:(z⁻¹)^(2*m+1)=1:=by rw [inv_pow,P,inv_one]
  have Nin:z⁻¹≠-1:=by
    intro E
    apply NZ
    have T:=congrArg (fun a:ℂ=>a⁻¹) E
    simpa using T
  rw [alternating_geom m _ Pinv Nin]
  have N:1+z≠0:=by intro E;apply NZ;linear_combination E
  have Ni:1+z⁻¹≠0:=by intro E;apply Nin;linear_combination E
  have E:1+z⁻¹=(1+z)/z:=by field_simp [Z];ring
  rw [E,div_div_eq_mul_div]
  field_simp [Z,N] <;> ring

theorem actual_two_color_overlap(m:ℕ)(z:ℂ)(Z:z≠0)(P:z^(2*m+1)=1)(NZ:z≠-1):
    overlap 2 (2*m) z=(1/2:ℂ)^(2*m+1)*2*(((2*m:ℕ):ℂ)+2)/(1+z):=by
  rw [actual_cyclic_overlap 2 (2*m) z Z P]
  have H:(∑r:Fin (2*m+1),gapRead 2 (2*m) z r)=
      (1/2:ℂ)^(2*m+1)*∑r:Fin (2*m+1),(-1:ℂ)^(r:ℕ)*modeF z r:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    rw [gapRead,even_gap_trace m r (by have:=r.isLt;omega)]
    ring
  rw [H,alternating_wave m z Z P NZ]
  ring

theorem rapidity_readout(m:ℕ)(u:ℝ)(U:u≠0)
    (P:(((u:ℂ)+I/2)/((u:ℂ)-I/2))^(2*m+1)=1):
    overlap 2 (2*m) (((u:ℂ)+I/2)/((u:ℂ)-I/2))=
      (1/2:ℂ)^(2*m+1)*(((2*m:ℕ):ℂ)+2)*(((u:ℂ)-I/2)/(u:ℂ)):=by
  have D:(u:ℂ)-I/2≠0:=by intro E;have T:=congrArg Complex.im E;simp at T
  have A:(u:ℂ)+I/2≠0:=by intro E;have T:=congrArg Complex.im E;simp at T
  have B:(u:ℂ)≠0:=by exact_mod_cast U
  have N:((u:ℂ)+I/2)/((u:ℂ)-I/2)≠-1:=by
    intro E
    have T:=(div_eq_iff D).1 E
    apply B
    linear_combination T/2
  rw [actual_two_color_overlap m _ (div_ne_zero A D) P N]
  have C:1+((u:ℂ)+I/2)/((u:ℂ)-I/2)≠0:=by
    intro E;apply N;linear_combination E
  have H:1+((u:ℂ)+I/2)/((u:ℂ)-I/2)=2*(u:ℂ)/((u:ℂ)-I/2):=by
    apply (eq_div_iff D).2
    rw [add_mul,div_mul_cancel₀ _ D]
    ring
  have R:(2:ℂ)/(1+((u:ℂ)+I/2)/((u:ℂ)-I/2))=((u:ℂ)-I/2)/(u:ℂ):=by
    apply (div_eq_iff C).2
    rw [H]
    rw [div_mul_div_comm]
    apply (eq_div_iff (mul_ne_zero B D)).2
    ring
  calc
    _=(1/2:ℂ)^(2*m+1)*(((2*m:ℕ):ℂ)+2)*(2/(1+((u:ℂ)+I/2)/((u:ℂ)-I/2))):=by ring
    _=_:=by rw [R]

#print axioms actual_two_color_overlap
#print axioms rapidity_readout
end AdS5CFT4.Perturbative.DefectTwoMagnon
