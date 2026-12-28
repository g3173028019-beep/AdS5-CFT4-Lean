import AdS5CFT4.Localization.VirasoroLowEnergy
/-! # World-sheet R⁴ contact versus the IIB modular tree coefficient
λ=α′/4. Newton’s normalization and the common polarization tensor are
stripped on both sides. A single pole subtraction suffices at nonzero stu;
no amplitude for a particular AdS₅ KK polarization is being inferred. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.VirasoroContact
open VirasoroEuler VirasoroLowEnergy IIBR4Constant

def F (s t u l : ℝ) := amplitude (l*s) (l*t) (l*u)
def C3 (s t u : ℝ) := term3 s t u*zeta 3
def C5 (s t u : ℝ) := term5 s t u*zeta 5
def B (s t u : ℝ) := maj s t u*zeta 7

theorem near (x : ℝ) : ∀ᶠ l : ℝ in 𝓝 0, |l*x|≤1/2 := by
  have E : Tendsto (fun l : ℝ ↦|l*x|) (𝓝 0) (𝓝 0) := by simpa using ((tendsto_id (α:=ℝ) (x:=𝓝 0)).mul_const x).abs
  exact (E.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).mono (fun _ h ↦h.le)

theorem log_local {s t u : ℝ} (h : s+t+u=0) : ∀ᶠ l : ℝ in 𝓝 0,
    |log (F s t u l)-(l^3*C3 s t u+l^5*C5 s t u)| ≤ |l|^7*B s t u := by
  filter_upwards [near s,near t,near u] with l hs ht hu
  have K := log_band (x:=l*s) (y:=l*t) (z:=l*u) (by linear_combination l*h) hs ht hu
  unfold C3 C5 B F;convert K using 1
  · congr 1;unfold term3 term5;ring
  · unfold maj;simp only [abs_mul,mul_pow];ring

theorem expansion {s t u : ℝ} (h : s+t+u=0) : ∃ K : ℝ, 0≤K ∧ ∀ᶠ l : ℝ in 𝓝 0,
    |F s t u l-1-(l^3*C3 s t u+l^5*C5 s t u)|≤K*|l|^6 := by
  let c := |C3 s t u|+|C5 s t u|+|B s t u|
  have c₀ : 0≤c := by dsimp [c];positivity
  refine ⟨c^2+|B s t u|,by positivity,?_⟩
  have Z : Tendsto (fun l : ℝ ↦|l|^3*c) (𝓝 0) (𝓝 0) := by simpa using ((tendsto_id (α:=ℝ) (x:=𝓝 0)).abs.pow 3).mul_const c
  filter_upwards [log_local h,near s,near t,near u,(continuous_abs.tendsto (0:ℝ)).eventually_lt_const (by norm_num : |(0:ℝ)|<1),Z.eventually_lt_const zero_lt_one] with l H hs ht hu hl hc
  have p5 : |l|^5≤|l|^3 := pow_le_pow_of_le_one (abs_nonneg _) hl.le (by decide)
  have p7 : |l|^7≤|l|^3 := pow_le_pow_of_le_one (abs_nonneg _) hl.le (by decide)
  have r := H.trans (mul_le_mul p7 (le_abs_self _) (by have : 0≤zeta 7 := tsum_nonneg (fun _ ↦by positivity);unfold B maj;positivity) (by positivity))
  let a := l^3*C3 s t u+l^5*C5 s t u
  have A : |a|≤|l|^3*(|C3 s t u|+|C5 s t u|) := by
    unfold a;rw [mul_add];apply (abs_add_le _ _).trans;simp only [abs_mul,abs_pow];gcongr
  have L : |log (F s t u l)|≤|l|^3*c := by
    have T := abs_add_le (log (F s t u l)-a) a;rw [sub_add_cancel] at T
    change |log (F s t u l)-a|≤_ at r;dsimp [c];linear_combination (norm:=ring_nf) T+A+r <;> simp
  have Q := Real.abs_exp_sub_one_sub_id_le (L.trans hc.le);rw [exp_log (show 0<F s t u l from amplitude_pos hs ht hu)] at Q
  have D := abs_add_le (F s t u l-1-log (F s t u l)) (log (F s t u l)-a)
  have p76 : |l|^7≤|l|^6 := pow_le_pow_of_le_one (abs_nonneg _) hl.le (by decide)
  have R := H.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans (mul_le_mul_of_nonneg_right p76 (abs_nonneg _)))
  have d := pow_le_pow_left₀ (abs_nonneg _) L 2;rw [sq_abs] at d
  change |F s t u l-1-a| ≤ _;rw [show F s t u l-1-a=(F s t u l-1-log (F s t u l))+(log (F s t u l)-a) by ring]
  apply D.trans;apply (add_le_add (Q.trans d) R).trans_eq;ring

/-- Dividing by the nonzero kinematic product isolates α′³ R⁴, the
same 2ζ(3) as the true modular lattice constant-term computation. -/
theorem tree_contact {s t u : ℝ} (h : s+t+u=0) (hn : s*t*u≠0) :
    Tendsto (fun l : ℝ ↦(F s t u l-1)/(l^3*(s*t*u))) (𝓝[≠] 0) (𝓝 (2*zeta 3)) := by
  obtain ⟨K,hK,R⟩ := expansion h
  let c := s*t*u
  have A : C3 s t u/c=2*zeta 3 := by apply (div_eq_iff hn).2;unfold C3 term3;ring
  rw [←A];apply tendsto_iff_norm_sub_tendsto_zero.2
  have T : Tendsto (fun l : ℝ ↦(K*|l|^3+|C5 s t u| * |l|^2)/|c|) (𝓝[≠] 0) (𝓝 0) := by
    have C : Continuous (fun l : ℝ ↦(K*|l|^3+|C5 s t u| * |l|^2)/|c|) := by fun_prop
    simpa using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T (Eventually.of_forall (fun _ ↦norm_nonneg _))
  filter_upwards [self_mem_nhdsWithin,(R.filter_mono nhdsWithin_le_nhds)] with l hl r
  have ln : l≠0 := hl;have cn : c≠0 := hn
  rw [Real.norm_eq_abs,show (F s t u l-1)/(l^3*c)-C3 s t u/c=(F s t u l-1-l^3*C3 s t u)/(l^3*c) by field_simp [ln,cn] <;>ring,abs_div,abs_mul,abs_pow]
  apply (div_le_div_iff₀ (by positivity) (abs_pos.mpr cn)).2
  have D := abs_add_le (F s t u l-1-(l^3*C3 s t u+l^5*C5 s t u)) (l^5*C5 s t u)
  rw [show F s t u l-1-(l^3*C3 s t u+l^5*C5 s t u)+l^5*C5 s t u=F s t u l-1-l^3*C3 s t u by ring,abs_mul,abs_pow] at D
  exact (mul_le_mul_of_nonneg_right (D.trans (add_le_add r le_rfl)) (abs_nonneg c)).trans_eq (by ring)
/-- The next independent kinematic correction is the tree D⁴R⁴ contact,
not an extra exchange pole or an assumption about an AdS correlator. -/
theorem fifth_contact {s t u : ℝ} (h : s+t+u=0) (hn : s*t*u≠0) :
    Tendsto (fun l : ℝ ↦(F s t u l-1-l^3*C3 s t u)/(l^5*(s*t*u))) (𝓝[≠] 0)
      (𝓝 ((s^2+t^2+u^2)*zeta 5)) := by
  obtain ⟨K,hK,R⟩ := expansion h
  let c := s*t*u
  have A : C5 s t u/c=(s^2+t^2+u^2)*zeta 5 := by apply (div_eq_iff hn).2;unfold C5 term5;ring
  rw [←A];apply tendsto_iff_norm_sub_tendsto_zero.2
  have T : Tendsto (fun l : ℝ ↦K*|l|/|c|) (𝓝[≠] 0) (𝓝 0) := by
    have C : Continuous (fun l : ℝ ↦K*|l|/|c|) := by fun_prop
    simpa using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T (Eventually.of_forall (fun _ ↦norm_nonneg _))
  filter_upwards [self_mem_nhdsWithin,(R.filter_mono nhdsWithin_le_nhds)] with l hl r
  have ln : l≠0 := hl
  have cn : c≠0 := hn
  rw [Real.norm_eq_abs,show (F s t u l-1-l^3*C3 s t u)/(l^5*c)-C5 s t u/c=
      (F s t u l-1-(l^3*C3 s t u+l^5*C5 s t u))/(l^5*c) by field_simp [ln,cn] <;>ring,abs_div,abs_mul,abs_pow]
  apply (div_le_div_iff₀ (by positivity) (abs_pos.mpr cn)).2
  exact (mul_le_mul_of_nonneg_right r (abs_nonneg c)).trans_eq (by ring)

open IIBR4Lattice
/-- The coefficient obtained by integrating the independently supplied modular
lattice over its true axion period has the same stripped tree normalization. -/
theorem modular_tree : Tendsto (fun y : ℝ ↦ if h : 0<y then
      (∫ x in (0:ℝ)..1,E (point x y h))/(y*sqrt y) else 0) atTop (𝓝 (2*zeta 3)) := by
  have Y : Tendsto (fun y : ℝ ↦ 1/y^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2≠0))
  have T := (Y.const_mul (4*zeta 2)).const_add (2*zeta 3)
  rw [mul_zero,add_zero] at T
  apply T.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [dif_pos hy,constant hy]
  have S := sq_sqrt hy.le
  field_simp [hy.ne',(sqrt_pos.2 hy).ne'] <;>linear_combination (norm:=ring_nf) 4*zeta 2*S

#print axioms fifth_contact
#print axioms modular_tree
#print axioms tree_contact
#print axioms expansion
end AdS5CFT4.Localization.VirasoroContact
