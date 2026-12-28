import AdS5CFT4.Localization.HalfShiftBarnesMode
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
/-! Exact two-root half-shift Barnes curvature at zero physical Cartan.
Convergence uses a genuine harmonic-number limit and a finite telescoping
endpoint, with the two individually summable shifted series retained. -/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.HalfShiftBarnes
open MassKernel

def partialValue (k : ℕ) := 4*((harmonic k:ℝ)-(harmonic (2*k):ℝ))
  -1/((k:ℝ)+1/2)+1/(2*((k:ℝ)+1/2)^2)

theorem partial_step (k : ℕ) : partialValue (k+1)-partialValue k=
    mode k (-1/2) 0+mode k (1/2) 0 := by
  have P:=p_pos k
  have A : (0:ℝ)<(k:ℝ)+1/2 := by positivity
  have B : (0:ℝ)<(k:ℝ)+3/2 := by positivity
  have C : (0:ℝ)<(2:ℝ)*k+1 := by positivity
  have D : (0:ℝ)<(2:ℝ)*k+2 := by positivity
  have mz (d:ℝ) (hd:|d|≤1/2):mode k d 0=1/p k-p k/(p k+d)^2 := by
    have T:=shifted_pos k hd
    unfold mode
    simp only [zero_pow (by decide:2≠0),sub_zero,add_zero]
    field_simp [P.ne',T.ne'] <;> ring
  rw [mz (-1/2) (by norm_num),mz (1/2) (by norm_num)]
  unfold partialValue p
  have hs (n:ℕ) : (harmonic (n+1):ℝ)=(harmonic n:ℝ)+((n:ℝ)+1)⁻¹ := by
    rw [harmonic_succ]
    push_cast
    <;> rfl
  rw [show 2*(k+1)=2*k+1+1 by omega,hs k,hs (2*k+1),hs (2*k)]
  push_cast
  have K:(0:ℝ)<(k:ℝ)+1:=by positivity
  field_simp [A.ne',B.ne',C.ne',D.ne',K.ne']
  ring_nf
  have E : (0:ℝ)<1+(k:ℝ)*4+(k:ℝ)^2*4 := by positivity
  field_simp [E.ne']
  <;> ring

theorem partial_sum (k : ℕ) : ∑ j∈range k,(mode j (-1/2) 0+mode j (1/2) 0)=partialValue k := by
  induction k with
  | zero => norm_num [partialValue]
  | succ k ih =>
    rw [sum_range_succ,ih,←partial_step]
    ring

theorem harmonic_difference : Tendsto (fun k:ℕ ↦(harmonic k:ℝ)-(harmonic (2*k):ℝ))
    atTop (𝓝 (-log 2)) := by
  have M : Tendsto (fun k:ℕ ↦2*k) atTop atTop := by
    exact tendsto_atTop_atTop.mpr (fun b ↦⟨b,fun a ha ↦by omega⟩)
  have T:=tendsto_harmonic_sub_log.sub (tendsto_harmonic_sub_log.comp M)
  have U : Tendsto (fun k:ℕ ↦((harmonic k:ℝ)-log (k:ℝ))-
    ((harmonic (2*k):ℝ)-log ((2*k:ℕ):ℝ))-log 2) atTop (𝓝 (-log 2)) := by
    simpa using T.sub (tendsto_const_nhds (x:=log 2))
  apply U.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  have K:(k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  push_cast
  rw [log_mul (by norm_num : (2:ℝ)≠0) K]
  ring

theorem partial_limit : Tendsto partialValue atTop (𝓝 (-4*log 2)) := by
  have H : Tendsto (fun k:ℕ ↦((k:ℝ)+1/2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have F:=((harmonic_difference.const_mul (4:ℝ)).sub H).add ((H.pow 2).const_mul (1/2:ℝ))
  convert F using 1
  · funext k
    unfold partialValue
    have P:(0:ℝ)<(k:ℝ)+1/2:=by positivity
    field_simp [P.ne'] <;> ring
  · ring

theorem crossing_zero : kernel (-1/2) 0+kernel (1/2) 0= -4*log 2 := by
  have A:=summable_mode (d:=(-1/2)) (by norm_num) 0
  have B:=summable_mode (d:=(1/2)) (by norm_num) 0
  have L: Tendsto (fun k:ℕ ↦ ∑ j∈range k,(mode j (-1/2) 0+mode j (1/2) 0))
      atTop (𝓝 (kernel (-1/2) 0+kernel (1/2) 0)) := by
    unfold kernel;rw [←A.tsum_add B]
    exact (A.add B).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique L (partial_limit.congr (fun k ↦(partial_sum k).symm))

#print axioms crossing_zero
end AdS5CFT4.Localization.HalfShiftBarnes
