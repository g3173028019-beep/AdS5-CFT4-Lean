import AdS5CFT4.SUSY.TwistSixStringMixing

/-! # Genuine mixed string-loop lightcone limit through U³log²U
The one-loop triangle SG×R⁴ and the R⁴ bubble are selected separately.
There is an independent SG×D⁶R⁴ at the same λ order as the bubble: it
is not silently included. Both scalar contributions have all their true
lower-twist descendants at fixed V, not just a mean anomalous dimension. -/
open Real Filter
open scoped Topology ENNReal
noncomputable section
namespace AdS5CFT4.SUSY.MixedString
open Blocks MixedTree MixedDesc MixedCross PositiveBlock MixedRow OneLoopLC

def five (z:ℝ):=((gauss 5 5 10).sum (z:ℂ)).re
def fifthWave (x y:ℝ):=realWave 5 4 x y/(x*y)^5

theorem five_eq {z:ℝ}(p:0≤z)(h:z<1):five z=series 5 z:=by
  have A:=complex_series (h:=(5:ℝ)) (by norm_num) p h;norm_num at A;exact (congrArg Complex.re A).symm
theorem five_cont {z:ℝ}(p:0≤z)(h:z<1):ContinuousAt five z:=by
  have D:‖(z:ℂ)‖ₑ<1:=by apply ENNReal.coe_lt_coe.mpr;change ‖(z:ℂ)‖<1;simpa [Complex.norm_real,abs_of_nonneg p] using h
  have R:‖(z:ℂ)‖ₑ<(gauss 5 5 10).radius:=D.trans_le (gauss_radius 5 5 10 (by intro n t;have a:=congrArg Complex.re t;simp at a;linarith [Nat.cast_nonneg (α:=ℝ) n]))
  exact (slope_deriv _ R).real_of_complex.continuousAt

theorem fifth_det {x y:ℝ}(p:0<x)(h:x<1)(q:0<y)(k:y<1):
    fifthWave x y=(x*five x*seed4 y-y*five y*seed4 x)/(x-y):=by
  unfold fifthWave realWave;rw [seed_eq p.le h,seed_eq q.le k,five_eq p.le h,five_eq q.le k]
  rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,show (4:ℝ)=((4:ℕ):ℝ) by norm_num]
  simp only [Real.rpow_natCast];field_simp [p.ne',q.ne'] <;>ring

theorem fifth_limit {V:ℝ}(v:0<V)(h:V<1):Tendsto (fun b↦fifthWave (X V b) b)
    (𝓝[>] 0) (𝓝 (series 5 (1-V))):=by
  let z:=1-V
  have Z:0<z:=sub_pos.mpr h
  have Z1:z<1:=by dsimp [z];linarith
  have T:Tendsto (X V) (𝓝[>] 0) (𝓝 z):=by simpa [X,z] using (xjet V).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have B:Tendsto (fun y:ℝ↦y) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have K:=(((T.mul ((five_cont Z.le Z1).tendsto.comp T)).mul ((seed_cont (by norm_num:0≤(0:ℝ)) (by norm_num)).tendsto.comp B)).sub
    ((B.mul ((five_cont (by norm_num:0≤(0:ℝ)) (by norm_num)).tendsto.comp B)).mul ((seed_cont Z.le Z1).tendsto.comp T))).div (T.sub B) (by simpa using Z.ne')
  rw [seed_zero,zero_mul,zero_mul,sub_zero,mul_one,sub_zero,mul_div_cancel_left₀ _ Z.ne',five_eq Z.le Z1] at K
  apply K.congr';filter_upwards [range' v h,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with b R Q
  exact (fifth_det R.1 R.2.1 Q (R.2.2.trans R.2.1)).symm

def rawLimit (V a c b:ℝ):=(scaledWave a (X V b) b + (b*X V b)*(c*fifthWave (X V b) b)-a*seed4 (1-V))/(b*X V b)

theorem both_shells {V:ℝ}(v:0<V)(h:V<1)(a c:ℝ):
    Tendsto (rawLimit V a c) (𝓝[>] 0) (𝓝 ((a*(32/63)+c)*series 5 (1-V))):=by
  have A:=scaled_ancestor (z:=1-V) (sub_pos.mpr h) (by linarith) a
  rw [sub_sub_cancel] at A
  rw [add_mul];apply (A.add ((fifth_limit v h).const_mul c)).congr'
  filter_upwards [range' v h,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with b R Q
  change 0<b at Q;unfold rawLimit;field_simp [Q.ne',R.1.ne'];ring

/-- Match the separately known twist-four cut to the measured twist-six
matrix correction, with the ζ factors stripped and c⁻² unaltered. -/
theorem measured {V:ℝ}(v:0<V)(h:V<1):
    Tendsto (rawLimit V (432/7) (138240/49)) (𝓝[>] 0) (𝓝 ((139776/49)*series 5 (1-V))) ∧
    Tendsto (rawLimit V (233280/49) (597196800/343)) (𝓝[>] 0) (𝓝 ((598026240/343)*series 5 (1-V))):=by
  exact ⟨by convert both_shells v h (432/7) (138240/49) using 1 <;>norm_num,
    by convert both_shells v h (233280/49) (597196800/343) using 1 <;>norm_num⟩

#print axioms fifth_limit
#print axioms measured
end AdS5CFT4.SUSY.MixedString
