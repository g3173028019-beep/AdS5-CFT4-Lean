import AdS5CFT4.Localization.WilsonOpenCount
/-! For the actual single-impurity open asymptotic Bethe equation,
strong monotonicity closes the full physical momentum interval
for each fixed finite coupling and sufficiently long chain.
Every admissible mode has exactly one root and every interior
solution is of this form. No finite-L wrapping is inferred. -/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonOpen
open Perturbative.MagnonRep

lemma phase_one(t:ℝ):phase t=1↔∃j:ℤ,t=2*π*(j:ℝ):=by
  unfold phase
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨j,M⟩
    refine ⟨j,?_⟩
    have E:=congrArg Complex.im M
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.intCast_re,Complex.intCast_im,
      Complex.mul_re,show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num] at E
    linarith
  · rintro ⟨j,M⟩
    refine ⟨j,?_⟩
    rw [M];push_cast;ring

theorem actual_root_iff{g p:ℝ}(G:0<g)(P:p∈Ioo 0 π)(n:ℕ):
    source g n p=1↔∃j:ℤ,count g n p=2*π*(j:ℝ):=by rw [actual_source G P,phase_one]

theorem mode_unique{g:ℝ}(G:0<g)(n j:ℕ)(N:cap g < 2*(n:ℝ))(M:0 < j)(H:j < n):
    ∃! p:ℝ,p∈Ioo 0 π ∧ count g n p=2*π*(j:ℝ) ∧ source g n p=1:=by
  have A:2*π*(j:ℝ)∈Ioo (count g n 0) (count g n π):=by
    rw [count_zero,count_pi G]
    constructor
    · positivity
    · nlinarith [Real.pi_pos,(show (j:ℝ)<n by exact_mod_cast H)]
  obtain ⟨p,P,E⟩:=intermediate_value_Icc Real.pi_pos.le (count_cont g n).continuousOn (Ioo_subset_Icc_self A)
  have S:p∈Ioo 0 π:=by
    constructor
    · by_contra! K
      have Z:p=0:=le_antisymm K P.1
      rw [Z] at E
      linarith [A.1]
    · by_contra! K
      have Z:p=π:=le_antisymm P.2 K
      rw [Z] at E
      linarith [A.2]
  have R:source g n p=1:=(actual_root_iff G S n).mpr ⟨(j:ℤ),by exact_mod_cast E⟩
  refine ⟨p,⟨S,E,R⟩,?_⟩
  intro q Q
  exact (count_strict n N).injective (Q.2.1.trans E.symm)

theorem no_extra_root{g p:ℝ}(G:0<g)(n:ℕ)(N:cap g < 2*(n:ℝ))(P:p∈Ioo 0 π)(R:source g n p=1):
    ∃! j:ℕ,0 < j ∧ j < n ∧ count g n p=2*π*(j:ℝ):=by
  obtain ⟨z,Z⟩:=(actual_root_iff G P n).mp R
  have H:=count_strict n N
  have A:=H P.1
  have B:=H P.2
  rw [count_zero,Z] at A
  rw [count_pi G,Z] at B
  have C:0<(z:ℝ):=by
    by_contra! K
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (show 0≤2*π by positivity) K)) A
  have D:(z:ℝ)<n:=by
    by_contra! K
    have E:=mul_le_mul_of_nonneg_left K (show 0≤2*π by positivity)
    nlinarith only [E,B]
  have Z0:0<z:=by exact_mod_cast C
  have ZN:z<(n:ℤ):=by exact_mod_cast D
  obtain ⟨j,M⟩:=Int.eq_ofNat_of_zero_le Z0.le
  have F:0 < j:=by exact_mod_cast (show 0<(j:ℤ) by rwa [←M])
  have T:j < n:=by exact_mod_cast (show (j:ℤ)<(n:ℤ) by rwa [←M])
  rw [M,Int.cast_natCast] at Z
  refine ⟨j,⟨F,T,Z⟩,?_⟩
  intro k K
  have Q:=K.2.2.symm.trans Z
  have P0:0<2*π:=by positivity
  have W:(k:ℝ)=j:=mul_left_cancel₀ P0.ne' Q
  exact_mod_cast W

lemma root_error{g p:ℝ}(n j:ℕ)(N:0<n)(E:count g n p=2*π*(j:ℝ)):
    |p-π*(j:ℝ)/(n:ℝ)|≤cap g*|p|/(2*(n:ℝ)):=by
  have A:=correction_lip g p 0
  rw [correction_zero,sub_zero,sub_zero] at A
  unfold count at E
  have B:2*(n:ℝ)*(p-π*(j:ℝ)/(n:ℝ))= -correction g p:=by field_simp [show (n:ℝ)≠0 by positivity];nlinarith
  have C:=congrArg abs B
  rw [abs_mul,abs_of_pos (by positivity:0<2*(n:ℝ)),abs_neg] at C
  apply (le_div_iff₀ (by positivity:0<2*(n:ℝ))).mpr
  rw [mul_comm,C]
  exact A

#print axioms mode_unique
#print axioms no_extra_root
#print axioms root_error
end AdS5CFT4.Localization.WilsonOpen
