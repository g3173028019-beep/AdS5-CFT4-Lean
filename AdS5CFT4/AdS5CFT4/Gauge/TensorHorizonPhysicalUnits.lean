import AdS5CFT4.Gauge.TensorHorizonObstruction
/-! Physical units of the local tensor resonance. The polynomial
obstruction lives in the complexified squared spatial momentum; no
unstable real k or upper-half-plane pole is inferred. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Complex Real Set
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.ShearSpectral (black)
def complexEF (q κ:ℂ) (s:ℝ) (Y D DD:ℂ):ℂ:=
  (black s:ℂ)*DD+((df s:ℂ)-3*(black s:ℂ)/(s:ℂ)-2*q)*D+(3*q/(s:ℂ)-κ)*Y
theorem complexification_real (q:ℂ) (k s:ℝ) (Y D DD:ℂ):
    complexEF q ((k:ℂ)^2) s Y D DD=dimEF q k s Y D DD:=rfl
theorem complex_horizon_row {q κ:ℂ} {s:ℝ} (hs:0<s) (Y D DD:ℂ):
    (s:ℂ)*complexEF q κ s Y (-D) DD=
    P ((1-s:ℝ):ℂ)*DD+Q q ((1-s:ℝ):ℂ)*D+R q κ ((1-s:ℝ):ℂ)*Y:=by
  unfold complexEF df black P Q R;push_cast;field_simp [ofReal_ne_zero.mpr hs.ne'] <;>ring
theorem physical_matsubara {L H T:ℝ} (hl:0<L) (hh:0<H)
    (temperature:T=H/(Real.pi*L^2)) (n:ℕ) (Ω:ℂ):
    -I*Ω*(L:ℂ)^2/(H:ℂ)=horizonQ n ↔ Ω= -(2*Real.pi*T*n:ℝ)*I:=by
  have l:(L:ℂ)≠0:=ofReal_ne_zero.mpr hl.ne'
  have h:(H:ℂ)≠0:=ofReal_ne_zero.mpr hh.ne'
  have v:(-(2*Real.pi*T*n:ℝ):ℂ)*I=-(2:ℂ)*(H:ℂ)*(n:ℂ)/(L:ℂ)^2*I:=by
    rw [temperature];push_cast;field_simp [l,ofReal_ne_zero.mpr Real.pi_ne_zero] <;>ring
  rw [v];unfold horizonQ
  constructor
  · intro e
    field_simp [h] at e
    field_simp [l]
    linear_combination I*e+Ω*(L:ℂ)^2*I_sq
  · intro e;rw [e]
    calc _=2*(n:ℂ)*I^2:=by field_simp [l,h] <;>ring
      _=_:=by rw [I_sq];ring
theorem dimensionless_local_obstruction {n:ℕ} (p:0<n):
    ∃k:ℂ,(hMatrix n (k^2)).det=0:=by
  obtain ⟨κ,H⟩:=every_level_has_obstruction p
  obtain ⟨k,E⟩:=IsAlgClosed.exists_pow_nat_eq κ (n:=2) (by norm_num)
  exact ⟨k,by rw [E];exact H⟩
#print axioms complex_horizon_row
#print axioms physical_matsubara
#print axioms dimensionless_local_obstruction
end AdS5CFT4.Gauge.TensorMomentum.Frobenius

