import AdS5CFT4.SUSY.SchurLimits
import AdS5CFT4.SUSY.RadialLongProfile

/-! # Absolute envelope of the genuine two-variable long stress superblock
The positive Schur partial sums converge to the actual normalized divided
difference. Every separated pair in the unit disk is bounded by the real
positive block at the maximal radius. Coincident pairs on the analytic
sheet follow by continuity, not by setting the bare divided difference zero. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open AdS5CFT4.SUSY.PositiveBlock AdS5CFT4.SUSY.Blocks AdS5CFT4.SUSY.Long2222 Finset Filter
open scoped Topology
abbrev F (h:ℝ) (x:ℂ) := (gauss h h (2*h)).sum x
def quotient (L:ℝ) (k:ℕ) (x y:ℂ) :=
  (x^k*F (L+k) x*F L y-y^k*F (L+k) y*F L x)/(x-y)

theorem partial_limit {L:ℝ} (l:0<L) (k:ℕ) {x y:ℂ} (X:‖x‖<1) (Y:‖y‖<1) (ne:x≠y) :
    Tendsto (polSum L k x y) atTop (𝓝 (quotient L k x y)) := by
  have h:0<L+k := by positivity
  have Q:=(((shifted_sum h X k).tendsto_sum_nat.mul (gaussian_sum l Y).tendsto_sum_nat).sub
    ((shifted_sum h Y k).tendsto_sum_nat.mul (gaussian_sum l X).tendsto_sum_nat)).div_const (x-y)
  apply Q.congr'
  filter_upwards with n
  change (seedSum _ x n*seedSum _ y n-seedSum _ y n*seedSum _ x n)/(x-y)=_
  rw [←partial_identity,mul_div_cancel_left₀ _ (sub_ne_zero.mpr ne)]

theorem quotient_norm {L r:ℝ} (l:0<L) {k:ℕ} (k1:0<k) {x y:ℂ} (r0:0<r) (r1:r<1)
    (hx:‖x‖≤r) (hy:‖y‖≤r) (ne:x≠y) :
    ‖quotient L k x y‖≤r^k/r*((k:ℝ)*series (L+k) r*series L r+jetMinor L (L+k) r) :=
  le_of_tendsto_of_tendsto' (partial_limit l k (hx.trans_lt r1) (hy.trans_lt r1) ne).norm
    (major_limit l r0 r1) (norm_partial l k1 hx hy)

theorem factor (L:ℝ) (k:ℕ) {x y:ℂ} (nx:x≠0) (ny:y≠0) (ne:x≠y) :
    block (seed 0 0 ((L+k:ℝ):ℂ)) (seed 0 0 (L:ℂ)) x y/(x*y)^2=
    x^((L-1:ℝ):ℂ)*y^((L-1:ℝ):ℂ)*quotient L k x y := by
  unfold block alternating seed pref quotient
  simp only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_sub,Complex.ofReal_one,add_zero,
    Complex.cpow_add _ _ nx,Complex.cpow_add _ _ ny,Complex.cpow_natCast,Complex.cpow_sub _ _ nx,
    Complex.cpow_sub _ _ ny,Complex.cpow_one,F]
  field_simp [nx,ny,sub_ne_zero.mpr ne]

theorem separated_envelope {d r:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) {x y:ℂ} (r0:0<r) (r1:r<1)
    (hx:‖x‖≤r) (hy:‖y‖≤r) (nx:x≠0) (ny:y≠0) (ne:x≠y) :
    ‖regularAtomic d ℓ x y‖≤(regularAtomic d ℓ r r).re := by
  let L:=lower d ℓ;let k:=ℓ+1
  obtain ⟨l,h⟩:=ordered_weights bound
  have l1:0≤L-1 := by unfold L lower;linarith
  have k1:0<k := by dsimp [k];omega
  have B:=quotient_norm l k1 r0 r1 hx hy ne
  have P:‖x‖^(L-1)*‖y‖^(L-1)≤r^(L-1)*r^(L-1) :=
    mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hx l1) (Real.rpow_le_rpow (norm_nonneg _) hy l1)
      (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg r0.le _)
  have e:r^(L-1)*r^(L-1)*(r^k/r)=r^d := by
    rw [←Real.rpow_natCast r k,←Real.rpow_sub_one r0.ne',←Real.rpow_add r0,←Real.rpow_add r0]
    congr 1; unfold L lower k;push_cast;ring
  rw [regular_off _ _ ne,atomic,dolanOsborn,←(real_weights d ℓ).1,←(real_weights d ℓ).2,h,
    factor _ _ nx ny ne,norm_mul,norm_mul,Complex.norm_cpow_real,Complex.norm_cpow_real,
    regular_profile bound r0 r1,Complex.ofReal_re]
  change ‖x‖^(L-1)*‖y‖^(L-1)*‖quotient L k x y‖≤r^d*profile d ℓ r
  calc
    _≤(r^(L-1)*r^(L-1))*(r^k/r*((k:ℝ)*series (L+k) r*series L r+jetMinor L (L+k) r)) :=
      mul_le_mul P B (norm_nonneg _) (by positivity)
    _=_ := by rw [←mul_assoc,e]; unfold profile;rw [h]

/-- The diagonal estimate also holds at complex equal roots in the interior
of the chosen analytic sheet, where the Wronskian is the actual value. -/
theorem disk_envelope {d r:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) {x y:ℂ} (r0:0<r) (r1:r<1)
    (hx:‖x‖<r) (hy:‖y‖<r) (X:x∈Complex.slitPlane) (Y:y∈Complex.slitPlane) :
    ‖regularAtomic d ℓ x y‖≤(regularAtomic d ℓ r r).re := by
  have nx:=Complex.slitPlane_ne_zero X;have ny:=Complex.slitPlane_ne_zero Y
  by_cases ne:x=y
  · subst y
    have h0:‖x‖ₑ<1 := ENNReal.coe_lt_coe.mpr (show ‖x‖₊<1 from hx.trans r1)
    have T:=(regular_holo bound (show InPatch x from ⟨h0,X⟩) nx).continuousAt.norm.tendsto.mono_left
      (nhdsWithin_le_nhds (s:={x}ᶜ))
    apply le_of_tendsto T
    have sm0 : ∀ᶠ w:ℂ in 𝓝 x,‖w‖<r := (isOpen_lt (continuous_norm (E:=ℂ)) (continuous_const (y:=r))).mem_nhds hx
    have sm := sm0.filter_mono (nhdsWithin_le_nhds (s:={x}ᶜ))
    filter_upwards [sm,(eventually_ne_nhds nx).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w wr wn wx
    exact separated_envelope bound r0 r1 wr.le hx.le wn nx wx
  · exact separated_envelope bound r0 r1 hx.le hy.le nx ny ne

#print axioms disk_envelope
end AdS5CFT4.SUSY.Schur
