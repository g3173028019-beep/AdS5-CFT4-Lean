import AdS5CFT4.Gauge.BulkSoundDispersion
import AdS5CFT4.Gauge.SoundHydrodynamics

/-! # Real transport readout: second-order conformal relaxation time
At linear order on the flat neutral state the BRSSS trace-free stress
has π^{zz}=−4η(1−τπ∂t)∂z v/3. The other nonlinear/curvature terms do not
enter this plane mode. Matching the *actual* bulk cubic sound coefficient,
not the shear k⁴ term, uniquely fixes 2πTτπ=2−log 2. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Real Filter Set
open scoped Topology
def dispersionBR (th q c : ℂ) := (1-(2/3:ℂ)*th*q^2)*c^2+(2/3:ℂ)*I*q*c-1/3

/-- In physical s=−iω units first-order Kubo D=η/w and the derivative
correction multiply the viscous stress by (1−τs). -/
theorem physical_landau {T D : ℝ} (hT : 0<T) (hD : D=1/(4*π*T)) (τ:ℝ) (c q : ℂ) :
    let k:ℂ:= (2*π*T:ℝ)*q
    let s:= -I*(2*π*T:ℝ)*q*c
    s^2+(4/3:ℂ)*D*k^2*s*(1-τ*s)+k^2/3 =
    -((2*π*T:ℝ):ℂ)^2*q^2*dispersionBR (2*π*T*τ:ℝ) q c := by
  dsimp only;rw [hD];unfold dispersionBR;push_cast
  field_simp [ofReal_ne_zero.mpr hT.ne',ofReal_ne_zero.mpr Real.pi_ne_zero];ring_nf;simp [I_sq];ring

theorem residual_limit {b : ℂ} (hb : b^2=1/3) {c : ℂ→ℂ} (cb : c 0=b) (cd : HasDerivAt c (-I/3) 0)
    (root : ∀ᶠ q in 𝓝 (0:ℂ),evans (c q) q=0) (th : ℂ) :
    Tendsto (fun q=>dispersionBR th q (c q)/q^2) (𝓝[≠] 0) (𝓝 ((2/9:ℂ)*(2-(Real.log 2:ℂ)-th))) := by
  have C:Tendsto c (𝓝[≠] 0) (𝓝 b) := cb ▸ cd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have S:Tendsto (fun q : ℂ=>(c q-b)/q) (𝓝[≠] 0) (𝓝 (-I/3)) := by
    apply cd.tendsto_slope.congr';filter_upwards with q;rw [slope_def_field,cb,sub_zero]
  have J:=sound_cubic hb cb cd root
  have R:=(((J.const_mul (2*b)).add (S.pow 2)).add (S.const_mul ((2/3:ℂ)*I))).sub ((C.pow 2).const_mul ((2/3:ℂ)*th))
  have e:2*b*(b*(3-2*(Real.log 2:ℂ))/6)+(-I/3)^2+(2/3:ℂ)*I*(-I/3)-((2/3:ℂ)*th)*b^2=
      (2/9:ℂ)*(2-(Real.log 2:ℂ)-th) := by ring_nf;simp only [I_sq,hb];ring
  rw [e] at R;apply R.congr';filter_upwards [self_mem_nhdsWithin] with q nq;change q≠0 at nq
  unfold dispersionBR;field_simp [nq];linear_combination -3*hb

theorem match_iff {b : ℂ} (hb : b^2=1/3) {c : ℂ→ℂ} (cb : c 0=b) (cd : HasDerivAt c (-I/3) 0)
    (root : ∀ᶠ q in 𝓝 (0:ℂ),evans (c q) q=0) (th : ℂ) :
    Tendsto (fun q=>dispersionBR th q (c q)/q^2) (𝓝[≠] 0) (𝓝 0) ↔ th=2-(Real.log 2:ℂ) := by
  have a:=residual_limit hb cb cd root th;constructor
  · intro h;have e:=tendsto_nhds_unique a h
    have w:= (mul_eq_zero.mp e).resolve_left (by norm_num);linear_combination -w
  · intro v;rw [v] at a ⊢;simpa using a

#print axioms physical_landau
#print axioms match_iff
end AdS5CFT4.Gauge.BulkSound
