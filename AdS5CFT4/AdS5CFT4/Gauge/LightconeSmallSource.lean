import AdS5CFT4.Gauge.LightconeFlux
/-! A controlled low-frequency limit of the exact lightlike UV source.
The hypergeometric parameters themselves degenerate as w→0; prove
the limit from a uniform geometric majorant on the actual series at
z=1/2. No continuity of an unconstructed special function is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.Lightcone
open Complex Filter Set
open AdS5CFT4.Gauge.ROptics.Source (wave derivC)
open scoped Topology

theorem phase_norm_le:‖((1+I:ℂ)/2)‖≤1:=by
  rw [norm_div]
  have L:=norm_add_le (1:ℂ) I
  simp only [norm_one,Complex.norm_I] at L
  norm_num at *
  linarith

theorem parameter_bounds {w:ℝ}(wp:0<w)(n:ℕ):
    ‖a w+n‖≤1+(n:ℝ)+w ∧ ‖b w+n‖≤(n:ℝ)+w ∧ (n:ℝ)+1≤‖c w+n‖:=by
  have J:‖((1+I:ℂ)/2)*(w:ℂ)‖≤w:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp]
    exact mul_le_of_le_one_left wp.le phase_norm_le
  have N:‖(n:ℂ)‖=(n:ℝ):=by
    rw [←Complex.ofReal_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  have N1:‖(1+(n:ℂ))‖=1+(n:ℝ):=by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine ⟨?_,?_,?_⟩
  · unfold a
    rw [show 1-(1+I)*(w:ℂ)/2+(n:ℂ)=(1+(n:ℂ))-((1+I)/2)*(w:ℂ) by ring]
    exact (norm_sub_le _ _).trans (by rw [N1];linarith [J])
  · unfold b
    rw [show -(1+I)*(w:ℂ)/2+(n:ℂ)=(n:ℂ)-((1+I)/2)*(w:ℂ) by ring]
    exact (norm_sub_le _ _).trans (by rw [N];linarith [J])
  · have R: (c w+n).re=(n:ℝ)+1:=by simp [c,Complex.mul_re];ring
    rw [←R];exact Complex.re_le_norm _

theorem ratio_bounds {w:ℝ}(wp:0<w)(w1:w≤1/2)(n:ℕ):‖ratio w n‖≤3/2:=by
  obtain ⟨A,B,C⟩:=parameter_bounds wp n
  have C0:0<‖c w+n‖:=(by positivity:0<(n:ℝ)+1).trans_le C
  have N1:‖(1+(n:ℂ))‖=1+(n:ℝ):=by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have X:‖a w+n‖/‖c w+n‖≤3/2:=by
    apply (div_le_iff₀ C0).mpr
    linarith
  have Y:‖b w+n‖/‖(1+(n:ℂ))‖≤1:=by
    rw [N1];apply (div_le_iff₀ (by positivity)).mpr;linarith
  unfold ratio
  rw [norm_mul,norm_div,norm_div]
  calc _≤(3/2)*1:=mul_le_mul X Y (by positivity) (by norm_num)
       _=_:=by ring

theorem first_bound {w:ℝ}(wp:0<w)(w1:w≤1/2):‖ratio w 0‖≤(3/2)*w:=by
  obtain ⟨A,B,C⟩:=parameter_bounds wp 0
  norm_num at A B C
  unfold ratio
  simp only [Nat.cast_zero,add_zero,norm_mul,norm_div,norm_one,div_one]
  have X:‖a w‖/‖c w‖≤3/2:=by
    apply (div_le_iff₀ ((by norm_num:0<(1:ℝ)).trans_le C)).mpr
    linarith
  exact mul_le_mul X B (norm_nonneg _) (by norm_num)

theorem tail_coeff_bound {w:ℝ}(wp:0<w)(w1:w≤1/2)(n:ℕ):
    ‖coeff w (n+1)‖≤w*(3/2:ℝ)^(n+1):=by
  induction n with
  | zero =>
    rw [coeff]
    simp only [coeff,norm_mul,norm_one,mul_one,Nat.zero_add,pow_one]
    simpa [mul_comm] using first_bound wp w1
  | succ n ih=>
    rw [coeff,norm_mul,pow_succ]
    have R:=ratio_bounds wp w1 (n+1)
    calc _≤(3/2:ℝ)*(w*(3/2:ℝ)^(n+1)):=mul_le_mul R ih (norm_nonneg _) (by norm_num)
         _=_:=by ring

theorem source_small_bound {w:ℝ}(wp:0<w)(w1:w≤1/2):‖source w-1‖≤3*w:=by
  have Z:‖(1/2:ℂ)‖<1:=by norm_num [norm_div]
  have S:=wave_sums (coeff_radii wp).1 Z
  have Rsum:Summable (fun n:ℕ=>w*(3/4:ℝ)^(n+1)):=
    (summable_nat_add_iff 1).mpr ((summable_geometric_of_lt_one (by norm_num:0≤(3/4:ℝ)) (by norm_num)).mul_left w)
  have B (n:ℕ):‖coeff w (n+1)*(1/2:ℂ)^(n+1)‖≤w*(3/4:ℝ)^(n+1):=by
    rw [norm_mul,norm_pow,show ‖(1/2:ℂ)‖=1/2 by norm_num [norm_div]]
    calc _≤(w*(3/2:ℝ)^(n+1))*(1/2:ℝ)^(n+1):=
          mul_le_mul_of_nonneg_right (tail_coeff_bound wp w1 n) (by positivity)
         _=_:=by rw [mul_assoc w,←mul_pow];norm_num
  have Nsum:Summable (fun n:ℕ=>‖coeff w (n+1)*(1/2:ℂ)^(n+1)‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) B Rsum
  rw [source_value,gauss,wave,S.tsum_eq_zero_add]
  simp only [coeff,pow_zero,mul_one,add_sub_cancel_left]
  calc
    _≤∑'n,‖coeff w (n+1)*(1/2:ℂ)^(n+1)‖:=norm_tsum_le_tsum_norm Nsum
    _≤∑'n,w*(3/4:ℝ)^(n+1):=Nsum.tsum_le_tsum B Rsum
    _=3*w:=by
      simp_rw [pow_succ]
      rw [show (fun n:ℕ=>w*((3/4:ℝ)^n*(3/4)))=(fun n=>(w*(3/4))*((3/4:ℝ)^n)) by funext n;ring,
        tsum_mul_left,tsum_geometric_of_lt_one (by norm_num:0≤(3/4:ℝ)) (by norm_num)]
      ring

theorem source_small_limit:Tendsto source (𝓝[>] (0:ℝ)) (𝓝 1):=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1/2)),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<ε/3 from by positivity))] with w wp w1 wh
  rw [dist_eq_norm]
  have pw:0<w:=wp
  have sw:w<1/2:=w1
  have ew:w<ε/3:=wh
  exact (source_small_bound pw sw.le).trans_lt (by linarith)

#print axioms source_small_bound
#print axioms source_small_limit
end AdS5CFT4.Gauge.Lightcone
