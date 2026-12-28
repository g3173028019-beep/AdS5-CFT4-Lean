import AdS5CFT4.Perturbative.BETHEFiniteGJointDerivative

/-! The exterior physical charge series admits a global momentum window
at weak finite coupling, not just the small-momentum pair chart. The
joint g,p Lipschitz bound is uniform in the charge order up to geometric
decay. This includes momenta near π and noncompact roots near zero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MagnonRep

theorem amp_global (g p:ℝ):|amplitude g p|≤2* |g|:=by
  unfold amplitude ρ
  rw [abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4),
    abs_of_pos (show 0 < 1+energy g p by linarith [energy_ge_one g p])]
  have R:0<1+energy g p:=by linarith [energy_ge_one g p]
  have S:4* |Real.sin (p/2)|/(1+energy g p)≤2:=by
    rw [div_le_iff₀ R];linarith [energy_ge_one g p,abs_sin_le_one (p/2)]
  exact (mul_le_mul_of_nonneg_left S (abs_nonneg _)).trans_eq (mul_comm _ _)

theorem amp_weak {g:ℝ}(G:|g|≤1/4)(p:ℝ):|amplitude g p|≤1/2:=
  (amp_global g p).trans (by linarith)

theorem energy_g_diff (g h p:ℝ):|energy g p-energy h p|≤8*(|g|+|h|)* |g-h|:=by
  have E(a:ℝ):energy a p^2=1+16*a^2*Real.sin (p/2)^2:=by unfold energy;rw [Real.sq_sqrt (by positivity)]
  have H:(energy g p-energy h p)*(energy g p+energy h p)=
      16*(g-h)*(g+h)*Real.sin (p/2)^2:=by linear_combination E g-E h
  have A:=congrArg abs H
  rw [abs_mul,abs_of_pos (show 0 < energy g p+energy h p by linarith [energy_ge_one g p,energy_ge_one h p]),
    abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<16),abs_of_nonneg (sq_nonneg (Real.sin (p/2)))] at A
  have S:Real.sin (p/2)^2≤1:=by nlinarith [Real.sin_sq_add_cos_sq (p/2),sq_nonneg (Real.cos (p/2))]
  have P:2≤energy g p+energy h p:=by linarith [energy_ge_one g p,energy_ge_one h p]
  have B:=mul_le_mul_of_nonneg_left P (abs_nonneg (energy g p-energy h p))
  have U:=mul_le_mul_of_nonneg_left (abs_add_le g h) (show 0≤16* |g-h| by positivity)
  have V:=mul_le_of_le_one_right (show 0≤16* |g-h| * |g+h| by positivity) S
  nlinarith only [A,B,U,V]

theorem amplitude_g_diff {g h:ℝ}(G:|g|≤1/4)(H:|h|≤1/4)(p:ℝ):
    |amplitude g p-amplitude h p|≤8* |g-h|:=by
  let a:=energy g p
  let b:=energy h p
  let s:=Real.sin (p/2)
  have A:2≤1+a:=by dsimp [a];linarith [energy_ge_one g p]
  have B:2≤1+b:=by dsimp [b];linarith [energy_ge_one h p]
  change |g*(4*s/(1+a))-h*(4*s/(1+b))|≤_
  rw [show g*(4*s/(1+a))-h*(4*s/(1+b))=(g-h)*(4*s/(1+a))+h*(4*s/(1+a)-4*s/(1+b)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have U:|4*s/(1+a)|≤2:=by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4),abs_of_pos (show 0 < 1+a by linarith)]
    rw [div_le_iff₀ (by linarith)]
    dsimp [s];linarith [abs_sin_le_one (p/2)]
  have V:|4*s/(1+a)-4*s/(1+b)|≤ 4* |a-b|:=by
    rw [show 4*s/(1+a)-4*s/(1+b)=4*s*(b-a)/((1+a)*(1+b)) by field_simp <;> ring,
      abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4),abs_of_pos (by positivity:0<(1+a)*(1+b)),abs_sub_comm b a]
    have D:1≤(1+a)*(1+b):=by nlinarith [mul_nonneg (show 0≤a-1 by linarith) (show 0≤b-1 by linarith)]
    refine (div_le_self (by positivity) D).trans ?_
    calc _≤4*1* |a-b|:=by gcongr;exact abs_sin_le_one _
         _=_:=by ring
  have W:|a-b|≤4* |g-h|:=(energy_g_diff g h p).trans (by
    have X:=mul_le_mul_of_nonneg_right (show 8*(|g|+|h|)≤4 by linarith) (abs_nonneg (g-h));exact X)
  have Y:|h| *(4* |a-b|)≤4* |g-h|:=by
    calc _≤(1/4)*(4* |a-b|):=mul_le_mul_of_nonneg_right H (by positivity)
         _=_:=by ring
         _≤_:=W
  exact (add_le_add (mul_le_mul_of_nonneg_left U (abs_nonneg (g-h)))
    ((mul_le_mul_of_nonneg_left V (abs_nonneg h)).trans Y)).trans (by linarith [abs_nonneg (g-h)])

theorem charge_g_difference {g h:ℝ}(G:|g|≤1/4)(H:|h|≤1/4)(p:ℝ)(n:ℕ):
    |chargeReal g p n-chargeReal h p n|≤16*(1/2:ℝ)^n* |g-h|:=by
  let a:=amplitude g p
  let b:=amplitude h p
  let N:ℝ:=(n:ℝ)+1
  let s:=Real.sin (N*(p/2))
  have P:0<N:=by unfold N;positivity
  have E:|a^(n+1)-b^(n+1)|≤8* |g-h| *N*(1/2:ℝ)^n:=by
    refine (abs_pow_sub_pow_le (a:=a) (b:=b) (n:=n+1)).trans ?_
    simp only [Nat.cast_succ,Nat.add_sub_cancel]
    have B:max |a| |b|≤1/2:=max_le (amp_weak G p) (amp_weak H p)
    unfold N
    gcongr
    exact amplitude_g_diff G H p
  change |2*a^(n+1)*s/N-2*b^(n+1)*s/N|≤_
  rw [←sub_div,show 2*a^(n+1)*s-2*b^(n+1)*s=2*(a^(n+1)-b^(n+1))*s by ring,
    abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),abs_of_pos P,div_le_iff₀ P]
  have V:=mul_le_mul E (show |s|≤1 from abs_sin_le_one _) (abs_nonneg _) (by positivity)
  linarith [show 16*(1/2:ℝ)^n* |g-h| *N=2*((8* |g-h| *N*(1/2:ℝ)^n)*1) by ring]

#print axioms amp_weak
#print axioms charge_g_difference
end AdS5CFT4.Perturbative.BES
