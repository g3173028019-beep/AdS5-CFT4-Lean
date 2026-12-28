import AdS5CFT4.Localization.AdjointWilsonFactorization
/-! # Genuine planar factorization of the adjoint Wilson circle
At fixed u=λ/4, the original normalized finite-N adjoint root
character converges to the square of the fundamental Bessel
readout. The two opposite-sign traces are NOT set independent:
their finite-N exchange correction is bounded and shown to vanish
after normalizing by the N²−1 rank. This naturally corresponds
to two disconnected fundamental orientation-reversed saddles only
at planar leading order. No interacting string annulus coefficient
is asserted from this argument.
-/
open Filter Set Real
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AdjointWilsonPlanar
open AdjointWilsonFactorization DoubleWilson

def rank(n:ℕ):ℕ:=n+2
instance rankNonzero(n:ℕ):NeZero (rank n):=⟨by unfold rank;omega⟩
theorem rank_atTop:Tendsto rank atTop atTop:=by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with n H
  unfold rank
  omega

def source(u:ℝ)(n:ℕ):ℝ:=sqrt (u/(rank n:ℝ))
def fundamental(u:ℝ)(n:ℕ):ℝ:=AdS5CFT4.Localization.wilson (rank n) (source u n)
def adjoint(u:ℝ)(n:ℕ):ℝ:=AdjointWilsonMeasure.wilson (rank n) (source u n)
def opposite(u:ℝ)(n:ℕ):ℝ:=connected (rank n) (source u n) (-source u n)
def doubled(u:ℝ)(n:ℕ):ℝ:=AdS5CFT4.Localization.wilson (rank n) (2*source u n)

theorem fundamental_limit {u:ℝ}(U:0≤u):
    Tendsto (fundamental u) atTop (𝓝 (besselRatio u)):=(wilson_planar_limit u U).comp rank_atTop

theorem doubled_limit {u:ℝ}(U:0≤u):
    Tendsto (doubled u) atTop (𝓝 (besselRatio (4*u))):=by
  have T: Tendsto (fun n:ℕ ↦AdS5CFT4.Localization.wilson (rank n) (sqrt ((4*u)/(rank n:ℝ)))) atTop
      (𝓝 (besselRatio (4*u))):=(wilson_planar_limit (4*u) (by positivity)).comp rank_atTop
  apply T.congr'
  filter_upwards with n
  have H:sqrt ((4*u)/(rank n:ℝ))=2*source u n:=by
    unfold source
    rw [show 4*u/(rank n:ℝ)=4*(u/(rank n:ℝ)) by ring,sqrt_mul (by norm_num :0≤(4:ℝ))]
    norm_num
  simp [doubled,H]

theorem inverse_rank:Tendsto (fun n:ℕ ↦(1:ℝ)/(rank n:ℝ)) atTop (𝓝 0):=
  tendsto_one_div_atTop_nhds_zero_nat.comp rank_atTop

theorem exchange_vanishes {u:ℝ}(U:0≤u):
    Tendsto (fun n:ℕ ↦opposite u n/(rank n:ℝ)^2) atTop (𝓝 0):=by
  have B:=((doubled_limit U).const_add 1).mul inverse_rank
  rw [mul_zero] at B
  apply squeeze_zero_norm' _ B
  filter_upwards with n
  have N0:0<rank n:=by unfold rank;omega
  have P:0<(rank n:ℝ):=by exact_mod_cast N0
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos P)]
  have H:=opposite_bound (rank n) N0 (source u n)
  change |connected (rank n) (source u n) (-source u n)|/(rank n:ℝ)^2≤(1+doubled u n)*(1/(rank n:ℝ))
  apply (div_le_iff₀ (sq_pos_of_pos P)).2
  unfold doubled
  calc
    _≤(rank n:ℝ)*(1+AdS5CFT4.Localization.wilson (rank n) (2*source u n)):=H
    _=_:=by field_simp [P.ne'] <;>ring

theorem actual_limit {u:ℝ}(U:0≤u):
    Tendsto (adjoint u) atTop (𝓝 ((besselRatio u)^2)):=by
  have W: Tendsto (fun n ↦fundamental u n^2) atTop (𝓝 ((besselRatio u)^2)):=(fundamental_limit U).pow 2
  have R: Tendsto (fun n:ℕ ↦1/(rank n:ℝ)^2) atTop (𝓝 0):=by simpa [div_pow] using inverse_rank.pow 2
  have C:=exchange_vanishes U
  have A:=C.add (W.mul R)
  rw [mul_zero,add_zero] at A
  have B:=A.sub R
  rw [sub_zero] at B
  have D: Tendsto (fun n:ℕ ↦1-1/(rank n:ℝ)^2) atTop (𝓝 1):=by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub R
  have K:=B.div D one_ne_zero
  rw [zero_div] at K
  have T:=W.add K
  rw [add_zero] at T
  apply T.congr'
  filter_upwards with n
  have N0:2≤rank n:=by unfold rank;omega
  have P:0<(rank n:ℝ):=by
    have H:(2:ℝ)≤rank n:=by exact_mod_cast N0
    linarith
  have D0:0<(rank n:ℝ)^2-1:=by
    have H:(2:ℝ)≤rank n:=by exact_mod_cast N0
    nlinarith [sq_nonneg ((rank n:ℝ)-2)]
  unfold adjoint
  rw [exact_factor (rank n) N0 (source u n)]
  change fundamental u n^2+(opposite u n/(rank n:ℝ)^2+fundamental u n^2*(1/(rank n:ℝ)^2)-1/(rank n:ℝ)^2)/
    (1-1/(rank n:ℝ)^2)=fundamental u n^2+(opposite u n+fundamental u n^2-1)/((rank n:ℝ)^2-1)
  field_simp [P.ne',D0.ne'] <;>ring

#print axioms actual_limit
end AdS5CFT4.Localization.AdjointWilsonPlanar
