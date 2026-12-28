import AdS5CFT4.Gauge.RNScalarEqualSTU
/-! The real equal-STU chart is not confined to exactly extremal
parameters. For any nonnegative canonical RN electric a and
positive L,H, the explicit inverse gives real positive h and
M,q with an actual STU horizon. Thus a small positive-T reduction
of a positive electric background remains within the same genuine
three-Cartan 5d truncation, not just an unrelated bottom-up metric. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real
open AdS5CFT4.Moduli.Charge
open AdS5CFT4.Moduli.STU
def inverseM (L H a:ℝ):ℝ:=L^2*AdS5CFT4.Moduli.Charge.horizonM L H a
def inverseQ (L H a:ℝ):ℝ:=a^2*L^2/(3*inverseM L H a)
def inverseH (L H a:ℝ):ℝ:=sqrt (H^2-inverseQ L H a)
theorem inverse_M_pos {L H a:ℝ} (lp:0<L) (hp:0<H):0 < inverseM L H a:=by
  unfold inverseM AdS5CFT4.Moduli.Charge.horizonM
  positivity
theorem inverse_Q_nonneg {L H a:ℝ} (lp:0<L) (hp:0<H):0 ≤ inverseQ L H a:=by
  unfold inverseQ
  positivity [inverse_M_pos (a:=a) lp hp]
theorem inverse_gap {L H a:ℝ} (lp:0<L) (hp:0<H):
    inverseM L H a*(H^2-inverseQ L H a)=H^6:=by
  unfold inverseQ
  field_simp [(inverse_M_pos (a:=a) lp hp).ne']
  unfold inverseM AdS5CFT4.Moduli.Charge.horizonM
  field_simp [lp.ne',hp.ne'] <;>ring
theorem inverse_gap_pos {L H a:ℝ} (lp:0<L) (hp:0<H):0<H^2-inverseQ L H a:=by
  have M:=inverse_M_pos (a:=a) lp hp
  have E:=inverse_gap (a:=a) lp hp
  exact (pos_of_mul_pos_right (E.symm ▸ pow_pos hp 6) M.le)
theorem inverse_horizon {L H a:ℝ} (lp:0<L) (hp:0<H) (a0:0≤a):
    let M:=inverseM L H a
    let q:=inverseQ L H a
    let h:=inverseH L H a
    0<M ∧ 0≤q ∧ 0<h ∧ rnRadius q h=H ∧ rnA L M q=a ∧ D (equalQ q) M h=0:=by
  intro M q h
  have Mp:0<M:=inverse_M_pos lp hp
  have q0:0≤q:=inverse_Q_nonneg lp hp
  have G:0<H^2-q:=inverse_gap_pos lp hp
  have hp':0<h:=sqrt_pos.mpr G
  have S:h^2=H^2-q:=sq_sqrt G.le
  have R:rnRadius q h=H:=by
    apply (sq_eq_sq₀ (radius_pos q0 hp').le hp.le).mp
    rw [radius_sq q0,S]
    ring
  have A:rnA L M q=a:=by
    apply (sq_eq_sq₀ (by unfold rnA;positivity) a0).mp
    rw [canonical_a_sq lp Mp.le q0]
    unfold q inverseQ
    have E:M=inverseM L H a:=rfl
    rw [←E]
    field_simp [Mp.ne',lp.ne'] <;>ring
  have D0:D (equalQ q) M h=0:=by
    unfold D P B equalQ
    rw [S]
    have E:M*(H^2-q)=H^6:=inverse_gap lp hp
    linear_combination -E
  exact ⟨Mp,q0,hp',R,A,D0⟩
#print axioms inverse_horizon
end AdS5CFT4.Gauge.RNScalar

