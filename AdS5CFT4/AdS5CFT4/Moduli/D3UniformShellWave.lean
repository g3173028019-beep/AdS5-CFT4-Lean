import AdS5CFT4.Moduli.D3ShellMean
import AdS5CFT4.Moduli.D3PartialWave

/-! Decoupled continuous UNIFORM D3 source shell, not an angular
truncation of a generic finite-center metric. The source distribution
is a physical continuum idealization; by integrating the actual 6d
Green kernel against Haar sphere area derive H=Q/max(r,R)^4 exactly.
The minimally coupled scalar has true original 10d metric weights
r^5,Hr^5,r^3, so the resulting radial operator retains the full
six-dimensional angular momentum and the shell interface. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell
open Real MeasureTheory Set AdS5CFT4.Moduli.Multi.Shell
open AdS5CFT4.Moduli.Absorb
open scoped BigOperators

def distributedWarp (Q R : ℝ) (p : D3Transverse) : ℝ :=
  (Q/Real.pi^3)*∫ ω:FiveSphere,shellGreen R p ω ∂sphereMeasure

def radialWarp (Q R r : ℝ) : ℝ := Q/(max R r)^4

theorem actual_distributedWarp {R : ℝ} (Rp : 0 < R) (Q : ℝ) (p : D3Transverse) :
    distributedWarp Q R p=radialWarp Q R ‖p‖ := by
  rw [distributedWarp,(actual_shell_green Rp p).2,radialWarp]
  field_simp [Real.pi_ne_zero] <;>ring

theorem radialWarp_pos {Q R : ℝ} (Qp : 0 < Q) (Rp : 0 < R) (r : ℝ) :
    0 < radialWarp Q R r := by
  unfold radialWarp
  exact div_pos Qp (pow_pos (Rp.trans_le (le_max_left _ _)) _)

theorem inside_warp (Q R r : ℝ) (h:r≤R) :
    radialWarp Q R r=Q/R^4 := by simp [radialWarp,max_eq_left h]
theorem outside_warp (Q R r : ℝ) (h:R≤r) :
    radialWarp Q R r=Q/r^4 := by simp [radialWarp,max_eq_right h]

/-- The harmonic normal flux has its actual full jump on the uniform
source shell. No totalized source singularities are substituted for
a differentiation theorem on the shell itself. -/
theorem radialWarp_inner_jet (Q R r : ℝ) (h:r<R) :
    HasDerivAt (radialWarp Q R) 0 r := by
  apply (hasDerivAt_const r (Q/R^4)).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds h] with x hx
  exact inside_warp _ _ _ hx.le

theorem radialWarp_outer_jet (Q : ℝ) {R r : ℝ} (Rp : 0 < R) (h:R<r) :
    HasDerivAt (radialWarp Q R) (-4*Q/r^5) r := by
  have rp := Rp.trans h
  have D := (hasDerivAt_const r Q).div ((hasDerivAt_id r).pow 4) (pow_ne_zero 4 rp.ne')
  have E : (0*r^4-Q*(4*r^3*1))/(r^4)^2 = -4*Q/r^5 := by
    field_simp [rp.ne'];ring
  have D' : HasDerivAt (fun x : ℝ ↦ Q/x^4) (-4*Q/r^5) r := by
    apply D.congr_deriv
    simpa using E
  apply D'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds h] with x hx
  exact outside_warp _ _ _ hx.le

theorem original_wave_weights {Q R : ℝ} (Qp : 0 < Q) (Rp : 0 < R) {r:ℝ} (rp : 0 < r) :
    let H:=radialWarp Q R r
    volumeRadial H r*(diagEntry H r 4)⁻¹=r^5 ∧
    volumeRadial H r*(diagEntry H r 0)⁻¹= -H*r^5 ∧
    (∀ i:Fin 10,5 ≤ i.val → volumeRadial H r*(diagEntry H r i)⁻¹=r^3) := by
  let H:=radialWarp Q R r
  have hp : 0 < H:=radialWarp_pos Qp Rp r
  obtain ⟨W,K⟩:=kinetic_weights hp rp
  exact ⟨W,K,fun i hi ↦ Partial.angular_kinetic_weight hp rp i hi⟩

/-- m2 is the four-dimensional Minkowski mass squared after Fourier
decomposition (omega²−|k|²), allowed to be negative when testing a
tachyon. The actual angular eigenvalue ell(ell+4) is from the checked
unit-S5 harmonic theorem and angular metric weight, not a fit. -/
def shellOp (ell:ℕ) (Q R m2 r f df ddf : ℝ) : ℝ :=
    r^2*ddf+5*r*df+(m2*r^2*radialWarp Q R r-(ell:ℝ)*((ell:ℝ)+4))*f

def divergenceOp (ell:ℕ) (Q R m2 : ℝ) (f : ℝ→ℝ) (r : ℝ) : ℝ :=
    deriv (fun x ↦ x^5*deriv f x) r
      + m2*radialWarp Q R r*r^5*f r - (ell:ℝ)*((ell:ℝ)+4)*r^3*f r

theorem actual_divergenceOp (ell : ℕ) (Q R m2 : ℝ) {f df:ℝ→ℝ} {ddf r:ℝ}
    (h : ∀ x,HasDerivAt f (df x) x) (hh : HasDerivAt df ddf r) :
    divergenceOp ell Q R m2 f r = r^3*shellOp ell Q R m2 r (f r) (df r) ddf := by
  have E : deriv f = df := funext fun x ↦ (h x).deriv
  have D : HasDerivAt (fun x : ℝ ↦ x^5*df x) (5*r^4*df r+r^5*ddf) r := by
    convert (((hasDerivAt_id r).pow 5).fun_mul hh) using 1
    · funext t;simp
    · simp [Pi.pow_apply]
  unfold divergenceOp shellOp
  rw [E,D.deriv]
  ring

#print axioms actual_distributedWarp
#print axioms radialWarp_outer_jet
#print axioms original_wave_weights
#print axioms actual_divergenceOp
end AdS5CFT4.Moduli.UniformShell
