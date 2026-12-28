import AdS5CFT4.Localization.LargeChargeRadialBound
import AdS5CFT4.Localization.LargeChargeRadialMoments
/-! Actual normalized cosine-hyperbolic series moment terms are
dominated uniformly in heavy depth j≥1. The walk bound at scale
1/(a+j+p+1) and p!(p+1)^p ≤ (2p)! give an entire exponential
majorant: [(4(a+3)c²)^p]/p!. No uniform saddle is assumed.
-/
noncomputable section
open Real Polynomial Filter
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeRadial
open TTStarRadialMeasure TTStarLaguerreTower TTStarHankel MassLocal
def actualMoment{N:ℕ}(N2:1<N)(j p:ℕ):ℝ:=
  Rread N2 ((C ((j:ℝ)⁻¹)*X)^p*(Lp N j)^2)/h (shape N) j
lemma change_scale{N:ℕ}(N2:1<N){s:ℝ}(S:0<s)(k:ℝ)(j p:ℕ):
    Rread N2 ((C (k*s)*X)^p*(Lp N j)^2)/h (shape N) j=
      k^p*entry N2 s p j j:=by
  rw [measured_diagonal N2 S]
  rw [show (C (k*s)*X)^p*(Lp N j)^2=C (k^p)*((C s*X)^p*(Lp N j)^2) by
    simp only [map_mul,mul_pow,map_pow];ring,radial_read_C,mul_div_assoc]
lemma actualMoment_bounds{N:ℕ}(N2:1<N){j:ℕ}(J:0<j)(p:ℕ):
    0  ≤  actualMoment N2 j p ∧
      actualMoment N2 j p  ≤  ((4*(shape N+3))*((p:ℝ)+1))^p:=by
  let d:ℝ:=shape N+j+p+1
  have D:0<d:=by unfold d;positivity [shape_positive N2]
  let k:ℝ:=d/(j:ℝ)
  have K:0<k:=div_pos D (by exact_mod_cast J)
  have E:k*d⁻¹=(j:ℝ)⁻¹:=by unfold k;field_simp [D.ne']
  have B:=entry_bounds N2 (inv_pos.2 D) p j j (by change d⁻¹*d  ≤  1;rw [inv_mul_cancel₀ D.ne'])
  have S:actualMoment N2 j p=k^p*entry N2 (d⁻¹) p j j:=by
    rw [actualMoment,←E,change_scale N2 (inv_pos.2 D)]
  have J':(1:ℝ)  ≤  j:=by exact_mod_cast J
  have H: k  ≤  (shape N+3)*((p:ℝ)+1):=by
    apply (div_le_iff₀ (by exact_mod_cast J)).2
    unfold d
    have A:=shape_positive N2
    have P:0  ≤  (p:ℝ):=by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 J') A.le,mul_nonneg (sub_nonneg.2 J') P,
      mul_nonneg (sub_nonneg.2 J') (mul_nonneg A.le P)]
  rw [S]
  refine ⟨mul_nonneg (pow_nonneg K.le _) B.1,?_⟩
  calc _ ≤  ((shape N+3)*((p:ℝ)+1))^p*4^p:=
        mul_le_mul (pow_le_pow_left₀ K.le H _) B.2 B.1 (by positivity [shape_positive N2])
    _=_:=by rw [←mul_pow];ring
def term{N:ℕ}(N2:1<N)(c:ℝ)(j p:ℕ):ℝ:=
  c^(2*p)*actualMoment N2 j p/((2*p).factorial:ℝ)
def major(N:ℕ)(c:ℝ)(p:ℕ):ℝ:=(4*(shape N+3)*c^2)^p/(p.factorial:ℝ)
theorem term_domination{N:ℕ}(N2:1<N)(c:ℝ){j:ℕ}(J:0<j)(p:ℕ):
    ‖term N2 c j p‖ ≤ major N c p:=by
  have A:=actualMoment_bounds N2 J p
  have H:0 ≤ c^(2*p):=by rw [pow_mul];positivity
  unfold term major
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg H A.1) (by positivity))]
  have F: (p.factorial:ℝ)*((p:ℝ)+1)^p ≤ ((2*p).factorial:ℝ):=by
    have T:=@Nat.factorial_mul_pow_le_factorial p p
    rw [show p+p=2*p by omega] at T
    exact_mod_cast T
  calc _ ≤ c^(2*p)*((4*(shape N+3))*((p:ℝ)+1))^p/((2*p).factorial:ℝ):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left A.2 H) (by positivity)
    _=(4*(shape N+3)*c^2)^p*((p:ℝ)+1)^p/((2*p).factorial:ℝ):=by
      rw [pow_mul,←mul_pow,←mul_pow]
      congr 2
      ring
    _ ≤ _:=by
      have P:(p.factorial:ℝ)>0:=by positivity
      have Q:((2*p).factorial:ℝ)>0:=by positivity
      have T:=mul_le_mul_of_nonneg_left F (show 0 ≤ (4*(shape N+3)*c^2)^p by positivity [shape_positive N2])
      apply (div_le_div_iff₀ Q P).2
      linarith
lemma major_summable(N:ℕ)(c:ℝ):Summable (major N c):=Real.summable_pow_div_factorial _
theorem term_limit{N:ℕ}(N2:1<N)(c:ℝ)(p:ℕ):
    Tendsto (fun j:ℕ↦term N2 c j p) atTop (𝓝 (c^(2*p)*((2*p).choose p:ℝ)/((2*p).factorial:ℝ))):=
  ((exact_moment_limit N2 p).const_mul _).div_const _
theorem genuine_series_limit{N:ℕ}(N2:1<N)(c:ℝ):
    Tendsto (fun j:ℕ↦∑' p,term N2 c j p) atTop
      (𝓝 (∑' p:ℕ, c^(2*p)*((2*p).choose p:ℝ)/((2*p).factorial:ℝ))):=by
  apply tendsto_tsum_of_dominated_convergence (major_summable N c) (term_limit N2 c)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j J p
  exact term_domination N2 c J p
#print axioms term_domination
#print axioms genuine_series_limit
end AdS5CFT4.Localization.LargeChargeRadial
