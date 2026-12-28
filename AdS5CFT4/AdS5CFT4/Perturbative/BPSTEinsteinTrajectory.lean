import AdS5CFT4.Perturbative.BPSTTransverseChart
import AdS5CFT4.Gauge.ShearGeometry

/-! # Recover the spin-two shift from actual AdS₅ polarization curvature

Use the opposite, determinant-preserving metric polarizations exp(±H) and the
difference of their true coordinate Ricci components. For H=zψ this is the
transverse H³ Casimir minus three. Only after this calculation introduce the
leading closed-string slope α′/2 and intercept spin two: in radius units
the physical Regge spin operator is 2−z(Ric₁−Ric₂)/(2T), T=R²/α′.
This is not a derivation of string Reggeization or of subleading trajectories. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.H3
open Real Filter AdS5CFT4.Gauge.ShearGeometry AdS5CFT4.Protected.Witten.ShearChord
open scoped Topology
set_option linter.unusedSimpArgs false

def shear (f:Field) :Field:=fun z x y=>z*f z x y
def trueJet (f:Field) (z x y:ℝ):Jet:=
  let h:=shear f
  ⟨exp (h z x y),-1/z,1/z^2,deriv (fun t=>h z t y) x,deriv (h z x) y,
    deriv (fun w=>h w x y) z,deriv (deriv (fun t=>h z t y)) x,deriv (deriv (h z x)) y,
    deriv (deriv (fun w=>h w x y)) z⟩

theorem radius_shear {f:ℝ→ℝ} {z:ℝ} (D:ContDiffAt ℝ 2 f z):
    deriv (fun w=>w*f w) z=f z+z*deriv f z ∧
    deriv (deriv (fun w=>w*f w)) z=2*deriv f z+z*deriv (deriv f) z:=by
  have E:deriv (fun w=>w*f w)=ᶠ[𝓝 z] fun w=>f w+w*deriv f w:=by
    filter_upwards [D.eventually (by decide)] with w H
    simpa using ((hasDerivAt_id w).fun_mul (H.differentiableAt (by norm_num)).hasDerivAt).deriv
  have U:ContDiffAt ℝ 1 (deriv f) z:=D.derivWithin (by decide)
  have S:=((D.differentiableAt (by norm_num)).hasDerivAt).fun_add
    ((hasDerivAt_id z).fun_mul (U.differentiableAt (by norm_num)).hasDerivAt)
  refine ⟨E.self_of_nhds,?_⟩;rw [E.deriv_eq]
  convert S.deriv using 1 <;>first | rfl | (simp only [id_eq];ring)

theorem ricci_shift (f:Field) {z:ℝ} (Z:0<z) (x y:ℝ)
    (D:ContDiffAt ℝ 2 (fun w=>f w x y) z):
    -z*(ric (trueJet f z x y) 1-ric (trueJet f z x y) 2)=spaceOp f z x y-3*f z x y:=by
  rw [anisotropic_einstein (trueJet f z x y) (exp_pos _) Z rfl]
  obtain ⟨J,K⟩:=radius_shear D
  have Y:shear f z x=fun t=>z*f z x t:=rfl
  simp only [trueJet,Y,shear,spaceOp,deriv_const_mul_field',J,K]
  field_simp [Z.ne'];ring

theorem chart_regular {f:ℝ→ℝ} (C:reg f 0) {z b:ℝ} (Z:0<z) (B:0<b) (x y:ℝ) (A:0<(z-b)^2+x^2+y^2):
    ContDiffAt ℝ 2 (fun w=>inChart f b w x y) z:=by
  have H:=chord_pos Z B A
  have Y:ContDiffAt ℝ 2 (fun w=>chord w b x y) z:=by unfold chord;fun_prop (disch:=positivity)
  have V:=ContDiffAt.comp (g:=arcosh) (f:=fun w=>chord w b x y) z (contDiffAt_arcosh H) Y
  exact ContDiffAt.comp (g:=f) (f:=arcosh ∘ (fun w=>chord w b x y)) z (C _ (arcosh_pos H)) V

def spinOperator (T:ℝ) (f:Field) (z x y:ℝ):=2*f z x y+
  (-z*(ric (trueJet f z x y) 1-ric (trueJet f z x y) 2))/(2*T)
def strongJ (T ν:ℝ):=2-(4+ν^2)/(2*T)

theorem actual_spin_wave {T z b:ℝ} (P:0<T) (Z:0<z) (B:0<b) (x y ν:ℝ) (A:0<(z-b)^2+x^2+y^2):
    spinOperator T (inChart (wave ν) b) z x y=strongJ T ν*inChart (wave ν) b z x y:=by
  unfold spinOperator;rw [ricci_shift _ Z x y (chart_regular (smooth_wave ν) Z B x y A),
    geometric_lap (smooth_wave ν) Z B x y A]
  exact spectral_forward P ν (arcosh_pos (chord_pos Z B A))

theorem leading_strong {lam:ℝ} (L:0<lam) (ν:ℝ):
    strongJ (√lam) 0=2-2/√lam ∧ strongJ (√lam) ν≤strongJ (√lam) 0 ∧
      (strongJ (√lam) ν=strongJ (√lam) 0 ↔ ν=0):=by
  have S:=sqrt_pos.mpr L;unfold strongJ
  constructor
  · ring
  constructor
  · apply sub_le_sub_left;apply div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · constructor
    · intro h;field_simp [S.ne'] at h;nlinarith
    · rintro rfl;rfl

end AdS5CFT4.Perturbative.Regge.H3
#print axioms AdS5CFT4.Perturbative.Regge.H3.actual_spin_wave
#print axioms AdS5CFT4.Perturbative.Regge.H3.leading_strong
