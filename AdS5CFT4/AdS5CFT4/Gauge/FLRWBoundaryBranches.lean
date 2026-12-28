import AdS5CFT4.Gauge.FLRWBoundaryGravity
/-! The actual mixed-boundary equation's two branches have opposite
responses to an ordinary NEC source with positive radiation. Their
meeting point is incompatible with a finite FLRW acceleration for
that source. No stability, cosmological singularity classification,
or physical model of 4d dynamical gravity is inferred. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real Filter
open scoped Topology

theorem actual_branch_response_factor {β S:ℝ}(bp:0<β):
    1-2*β*lowerBranch β S=sqrt (1-4*β*S) ∧
    1-2*β*upperBranch β S= -sqrt (1-4*β*S):=by
  unfold lowerBranch upperBranch
  constructor <;>field_simp [bp.ne'] <;>ring

theorem actual_branch_meeting {β S:ℝ}(bp:0<β)(H:ℝ)
    (F:H^2-β*H^4=S)(sing:1-4*β*S=0):
    1-2*β*H^2=0:=by
  have E:(1-2*β*H^2)^2=0:=by linear_combination -4*β*F+sing
  exact sq_eq_zero_iff.mp E

theorem actual_nec_cannot_hit_meeting
    {L G4 G5 μ a v w ρ p Λ:ℝ}
    (lp:0<L)(g4:0<G4)(g5:0<G5)(mp:0<μ)(ap:0<a)(nec:0≤ρ+p)
    (tt:mixedEinstein a v w 0+Λ= -(8*π*G4)*(ρ+blackEnergy L G5 μ a v))
    (xx:mixedEinstein a v w 1+Λ=8*π*G4*(p+blackPressure L G5 μ a v w)):
    1-4*anomalyCoupling L G4 G5*source L G4 G5 Λ μ a ρ>0:=by
  have bp:0<anomalyCoupling L G4 G5:=by unfold anomalyCoupling;positivity
  have E:=tt
  rw [actual_Einstein_time] at E
  have F:(v/a)^2-anomalyCoupling L G4 G5*(v/a)^4=source L G4 G5 Λ μ a ρ:=
    (actual_mixed_Friedmann L G4 G5 Λ μ a v ρ g5.ne' ap.ne').mp (by linear_combination -E)
  have D:0≤1-4*anomalyCoupling L G4 G5*source L G4 G5 Λ μ a ρ:=
    actual_quadratic_discriminant bp ((v/a)^2) (by convert F using 1 <;>ring)
  by_contra! h
  have sing:=le_antisymm h D
  have M:=actual_branch_meeting bp (v/a) F sing
  have A:=actual_mixed_acceleration g5.ne' ap.ne' L G4 Λ μ v w ρ p tt xx
  rw [M,zero_mul] at A
  have R:0<2*radiationCoupling L G4 G5*μ/a^4:=by unfold radiationCoupling;positivity
  have N:0≤4*π*G4*(ρ+p):=by positivity
  linarith

theorem actual_branch_acceleration_sign
    {L G4 G5 μ a v w ρ p Λ:ℝ}
    (lp:0<L)(g4:0<G4)(g5:0<G5)(mp:0<μ)(ap:0<a)(nec:0≤ρ+p)
    (tt:mixedEinstein a v w 0+Λ= -(8*π*G4)*(ρ+blackEnergy L G5 μ a v))
    (xx:mixedEinstein a v w 1+Λ=8*π*G4*(p+blackPressure L G5 μ a v w)):
    let β:=anomalyCoupling L G4 G5
    let S:=source L G4 G5 Λ μ a ρ
    ((v/a)^2=lowerBranch β S → w/a-(v/a)^2<0) ∧
    ((v/a)^2=upperBranch β S → 0<w/a-(v/a)^2):=by
  dsimp only
  have bp:0<anomalyCoupling L G4 G5:=by unfold anomalyCoupling;positivity
  have dis:=actual_nec_cannot_hit_meeting lp g4 g5 mp ap nec tt xx
  have Q:sqrt (1-4*anomalyCoupling L G4 G5*source L G4 G5 Λ μ a ρ)>0:=
    sqrt_pos.mpr dis
  have R:0<2*radiationCoupling L G4 G5*μ/a^4:=by unfold radiationCoupling;positivity
  have N:0≤4*π*G4*(ρ+p):=by positivity
  have A:=actual_mixed_acceleration g5.ne' ap.ne' L G4 Λ μ v w ρ p tt xx
  have K:=actual_branch_response_factor (S:=source L G4 G5 Λ μ a ρ) bp
  constructor
  · intro h
    have P:0<1-2*anomalyCoupling L G4 G5*(v/a)^2:=by rw [h,K.1];exact Q
    by_contra! n
    linarith [mul_nonneg P.le n]
  · intro h
    have P:1-2*anomalyCoupling L G4 G5*(v/a)^2<0:=by rw [h,K.2];linarith
    by_contra! n
    linarith [mul_nonneg_of_nonpos_of_nonpos P.le n]

theorem rationalized_lower {β S:ℝ}(bp:β≠0)(dis:0≤1-4*β*S):
    lowerBranch β S=2*S/(1+sqrt (1-4*β*S)):=by
  unfold lowerBranch
  have sn:1+sqrt (1-4*β*S)≠0:=by positivity
  field_simp [bp,sn]
  rw [show (1-sqrt (1-4*β*S))*(1+sqrt (1-4*β*S))=
    1-(sqrt (1-4*β*S))^2 by ring,sq_sqrt dis]
  ring

theorem actual_lower_Einstein_limit(S:ℝ):
    Tendsto (fun β=>lowerBranch β S) (𝓝[>] 0) (𝓝 S):=by
  have E:ContinuousAt (fun β:ℝ=>1-4*β*S) 0:=by fun_prop
  have pos:∀ᶠ β:ℝ in 𝓝 0,0<1-4*β*S:=
    continuousAt_const.eventually_lt E (by norm_num)
  have pe:∀ᶠ β:ℝ in 𝓝[>] 0,0<1-4*β*S:=nhdsWithin_le_nhds pos
  have eq:(fun β=>lowerBranch β S)=ᶠ[𝓝[>] 0] fun β=>2*S/(1+sqrt (1-4*β*S)):=by
    filter_upwards [pe,self_mem_nhdsWithin] with β hb h
    exact rationalized_lower (ne_of_gt (show 0<β from h)) hb.le
  have C:ContinuousAt (fun β:ℝ=>2*S/(1+sqrt (1-4*β*S))) 0:=by
    have P:ContinuousAt (fun β:ℝ=>1+sqrt (1-4*β*S)) 0:=
      continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp E)
    refine continuousAt_const.div P ?_
    change (1:ℝ)+sqrt (1-4*0*S)≠0
    positivity
  have D:Tendsto (fun β:ℝ=>2*S/(1+sqrt (1-4*β*S))) (𝓝[>] 0) (𝓝 S):=by
    have K:=C.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    convert K using 2 <;>norm_num
  exact D.congr' eq.symm

#print axioms actual_nec_cannot_hit_meeting
#print axioms actual_branch_acceleration_sign
#print axioms actual_lower_Einstein_limit
end AdS5CFT4.Gauge.FLRW
