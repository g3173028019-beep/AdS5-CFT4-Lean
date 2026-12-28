import AdS5CFT4.Perturbative.AdjointReggeLogProduct

/-! All integer azimuthal log modes, and the genuine square-log mode
obtained through the cosine product identity and two successive
absolutely controlled measured series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointRegge
open Real MeasureTheory

def logMode(r:ℝ)(k:ℤ):ℝ:=if k=0 then 0 else coeff r (k.natAbs-1)

theorem cw_abs(k:ℤ)(θ:ℝ):cw k θ=cw (k.natAbs:ℤ) θ:=by
  cases k with
  | ofNat k=>rfl
  | negSucc k=>
    unfold cw
    simp only [Int.natAbs_negSucc,Int.cast_negSucc,Int.cast_natCast]
    rw [neg_mul,cos_neg]

theorem actual_cw_mode(r:ℝ)(k n:ℕ):avg (fun θ=>cw (k:ℤ) θ*mode r n θ)=
    if k=n+1 then coeff r n/2 else 0:=by
  have E:(fun θ=>cw (k:ℤ) θ*mode r n θ)=
      fun θ=>coeff r n*(cw (k:ℤ) θ*cw (n+1) θ):=by
    funext θ;unfold mode cw;push_cast;ring
  unfold avg
  rw [E,integral_const_mul,cw_product_int]
  have L:((k:ℤ)+(n:ℤ)+1)≠0:=by omega
  have T:((k:ℤ)+((n:ℤ)+1))≠0:=by omega
  by_cases K:k=n+1
  · have W:((k:ℤ))=(n:ℤ)+1:=by omega
    rw [if_pos W,if_neg T,if_pos K,add_zero]
    field_simp <;>ring
  · have W:((k:ℤ))≠(n:ℤ)+1:=by omega
    simp [K,W,T]

theorem actual_logMode_nat {r:ℝ}(R:0≤r)(H:r<1)(k:ℕ):
    avg (fun θ=>cw (k:ℤ) θ*diskLog r θ)=logMode r k:=by
  have B(n:ℕ)(θ:ℝ):|cw (k:ℤ) θ*(2*mode r n θ)|≤2*|coeff r n|:=by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    have W:|cw (k:ℤ) θ|≤1:=abs_cos_le_one _
    calc
      _ ≤ 1*(2*|coeff r n|):=mul_le_mul W
        (mul_le_mul_of_nonneg_left (mode_bound r n θ) (by norm_num)) (by positivity) (by norm_num)
      _ = _ :=one_mul _
  have S:=avg_series (fun n θ=>cw (k:ℤ) θ*(2*mode r n θ))
    (fun θ=>cw (k:ℤ) θ*diskLog r θ) (fun n=>2*|coeff r n|)
    (fun n=>by unfold cw mode;fun_prop) B ((coeff_abs R H).mul_left 2)
    (fun θ=>(actual_log_fourier R H θ).mul_left (cw (k:ℤ) θ))
  have E(n:ℕ):avg (fun θ=>cw (k:ℤ) θ*(2*mode r n θ))=
      if k=n+1 then coeff r n else 0:=by
    have F:(fun θ=>cw (k:ℤ) θ*(2*mode r n θ))=
      fun θ=>2*(cw (k:ℤ) θ*mode r n θ):=by funext θ;ring
    rw [F,show avg (fun θ=>2*(cw (k:ℤ) θ*mode r n θ))=
      2*avg (fun θ=>cw (k:ℤ) θ*mode r n θ) by unfold avg;rw [integral_const_mul];ring,
      actual_cw_mode]
    split_ifs <;>ring
  simp_rw [E] at S
  rw [←S.tsum_eq]
  cases k with
  | zero=>simp [logMode]
  | succ k=>
    rw [tsum_eq_single k]
    · rw [if_pos rfl]
      change coeff r k = (if ((k+1:ℕ):ℤ)=0 then 0 else coeff r (((k+1:ℕ):ℤ).natAbs-1))
      simp only [Int.natCast_eq_zero,Nat.succ_ne_zero,if_false,Int.natAbs_natCast,Nat.succ_sub_one]
    · intro j J;simp [Ne.symm J]

theorem actual_logMode {r:ℝ}(R:0≤r)(H:r<1)(k:ℤ):
    avg (fun θ=>cw k θ*diskLog r θ)=logMode r k:=by
  simp_rw [cw_abs k]
  rw [actual_logMode_nat R H]
  change logMode r ((k.natAbs:ℕ):ℤ)=logMode r k
  unfold logMode
  rw [Int.natAbs_natCast]
  by_cases K:k=0 <;>simp [K]

theorem avg_add {f g:ℝ→ℝ}(F:Continuous f)(G:Continuous g):
    avg (fun θ=>f θ+g θ)=avg f+avg g:=by
  unfold avg
  rw [integral_add (circle_cont F) (circle_cont G)];ring

theorem avg_const_mul(c:ℝ)(f:ℝ→ℝ):avg (fun θ=>c*f θ)=c*avg f:=by
  unfold avg;rw [integral_const_mul];ring

theorem actual_log_square_mode {r:ℝ}(R:0≤r)(H:r<1)(k:ℤ):
    avg (fun θ=>cw k θ*(diskLog r θ*diskLog r θ))=
      ∑'m,coeff r m*(logMode r (k-(m+1))+logMode r (k+(m+1))):=by
  have B(m:ℕ)(θ:ℝ):|(2*mode r m θ)*(cw k θ*diskLog r θ)|≤
      (2*|coeff r m|)*logMajor r:=by
    have W:|cw k θ|≤1:=abs_cos_le_one _
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    have P:|cw k θ| *|diskLog r θ|≤logMajor r:=by
      calc _≤1*logMajor r:=mul_le_mul W (actual_log_bound R H θ) (abs_nonneg _)
            (by norm_num)
           _=_:=one_mul _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mode_bound r m θ) (by norm_num)) P (by positivity)
      (by positivity)
  have CC:Continuous (fun θ=>cw k θ*diskLog r θ):=
    (show Continuous (cw k) by unfold cw;fun_prop).mul (diskLog_cont R H)
  have S:=avg_series (fun m θ=>(2*mode r m θ)*(cw k θ*diskLog r θ))
    (fun θ=>diskLog r θ*(cw k θ*diskLog r θ)) (fun m=>(2*|coeff r m|)*logMajor r)
    (fun m=>(show Continuous (fun θ=>2*mode r m θ) by unfold mode;fun_prop).mul CC)
    B (((coeff_abs R H).mul_left 2).mul_right _) (fun θ=>(actual_log_fourier R H θ).mul_right _)
  have E(m:ℕ):avg (fun θ=>(2*mode r m θ)*(cw k θ*diskLog r θ))=
      coeff r m*(logMode r (k-(m+1))+logMode r (k+(m+1))):=by
    have F:(fun θ=>(2*mode r m θ)*(cw k θ*diskLog r θ))=
        fun θ=>coeff r m*(cw (k-(m+1)) θ*diskLog r θ+cw (k+(m+1)) θ*diskLog r θ):=by
      funext θ
      have M:mode r m θ=coeff r m*cw (m+1) θ:=by unfold mode cw;push_cast;rfl
      have G:2*cw k θ*cw (m+1) θ=cw (k-(m+1)) θ+cw (k+(m+1)) θ:=by
        unfold cw
        simp only [Int.cast_sub,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,Int.cast_one]
        rw [sub_mul,add_mul,two_mul_cos_mul_cos]
        congr 2 <;>ring
      rw [M]
      calc
        _=coeff r m*((2*cw k θ*cw (m+1) θ)*diskLog r θ):=by ring
        _=_:=by rw [G];ring
    have F1:Continuous (fun θ=>cw (k-(m+1)) θ*diskLog r θ):=
      (show Continuous (cw (k-(m+1))) by unfold cw;fun_prop).mul (diskLog_cont R H)
    have F2:Continuous (fun θ=>cw (k+(m+1)) θ*diskLog r θ):=
      (show Continuous (cw (k+(m+1))) by unfold cw;fun_prop).mul (diskLog_cont R H)
    rw [F,avg_const_mul,avg_add F1 F2,actual_logMode R H,actual_logMode R H]
  simp_rw [E] at S
  rw [S.tsum_eq]
  congr 1
  funext θ;ring

#print axioms actual_logMode
#print axioms actual_log_square_mode
end AdS5CFT4.Perturbative.AdjointRegge
