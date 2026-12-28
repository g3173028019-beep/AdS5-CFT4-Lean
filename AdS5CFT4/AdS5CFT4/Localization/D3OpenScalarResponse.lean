import AdS5CFT4.Localization.D3OpenElectricScalar
import AdS5CFT4.Localization.DefectScalarAbel
import AdS5CFT4.Localization.SymmetricD3Slope
/-! # Independent physical zero-mode defect response for the symmetric D3
The true source is an internal-angle mode on the unit AdS₂
straight-line Poincaré chart. At fixed electric displacement
its exact finite amplitude relative action differs from F1
only by a derived amplitude/volume rescaling. The measured
one-mode Hessian, source variance and Fourier Abel inversion are
therefore all controlled. The defect Ward C_phi=2B and the
specific scalar source interpretation are physical dictionary
inputs; the limiting numerical comparison is independent.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.D3OpenResponse
open DefectScalarString D3OpenElectric
def relative(u a k z t:ℝ):ℝ:=
    (optimum u (sinh u) (drive (cosh u) a (z*deriv (fun x↦DefectScalarString.u k x t) z)
       (z*deriv (DefectScalarString.u k z) t))-
      optimum u (sinh u) (drive (cosh u) 0 0 0))/z^2
theorem exact_relative {u:ℝ}(U:0 < u)(a k z t:ℝ):
    relative u a k z t=sinh u*cosh u^3*shift (a/cosh u) k z:=by
  unfold relative shift
  rw [saddle_routhian U,saddle_routhian U]
  have H:(z*deriv (fun x↦DefectScalarString.u k x t) z)^2+
      (z*deriv (DefectScalarString.u k z) t)^2=z^2*E k z:=by
    rw [mul_pow,mul_pow,←mul_add,energy_eq]
  rw [H,show (a/cosh u)^2*(z^2*E k z)=(a/cosh u)^2*z^2*E k z by ring]
  simp
  ring
def effective(u:ℝ):ℝ:=sinh u*cosh u
theorem fixed_charge_hessian {u k:ℝ}(U:0 < u)(K:0 < k)(t:ℝ):
    Tendsto (fun a:ℝ↦2*(∫z in Ioi (0:ℝ),relative u a k z t)/a^2)
      (𝓝[≠] 0) (𝓝 (effective u*k/2)):=by
  have C:=cosh_pos u
  have A:Tendsto (fun a:ℝ↦a/cosh u) (𝓝[≠] 0) (𝓝[≠] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have T:Tendsto (id:ℝ→ℝ) (𝓝 0) (𝓝 0):=tendsto_id
      simpa using (T.div_const (cosh u)).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with a A
      exact div_ne_zero A C.ne'
  have H:=((hessian K).comp A).const_mul (effective u)
  rw [show effective u*(k/2)=effective u*k/2 by ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with a A0
  have N:a≠0:=A0
  simp_rw [Function.comp_def,exact_relative U,integral_const_mul]
  unfold effective
  field_simp [C.ne',N]
theorem actual_symbol {u k:ℝ}(U:0 < u)(K:0 < k)(T t:ℝ):
    Tendsto (fun a:ℝ↦ -T*(2*(∫z in Ioi (0:ℝ),relative u a k z t)/a^2)/DefectScalarAbel.meanSquare k)
      (𝓝[≠] 0) (𝓝 (-T*effective u*k)):=by
  rw [DefectScalarAbel.average K]
  convert ((fixed_charge_hessian U K t).const_mul (-T)).div_const (1/2) using 1 <;>first | rfl | (funext a;ring) | ring
theorem separated_position (u T:ℝ){x:ℝ}(X:x≠0):
    Tendsto (fun η:ℝ↦-T*effective u*DefectScalarAbel.Abel η x)
      (𝓝[>] 0) (𝓝 (T*effective u/(π*x^2))):=by
  convert (DefectScalarAbel.Abel_limit X).const_mul (-T*effective u) using 1
  ring
theorem source_flux_norm{L gs α r:ℝ}(G:0 < gs)(A:0 < α)(R:0 < r)
    (N:ℕ)(F:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    {q:ℝ}(Q:0 < q):
    WilsonD3.scale L gs α*effective (arsinh q)/π=
      2*(N:ℝ)*q*sqrt (1+q^2)/π^2:=by
  rw [WilsonD3.calibrated_scale G A R N F]
  unfold effective
  rw [sinh_arsinh,cosh_arsinh]
  ring
theorem independent_Ward_numbers (k:ℕ→ℕ)(K:∀ᶠN in atTop,0 < k N)
    (fill:Tendsto (fun N↦CanonicalObservable.filling N (k N)) atTop (𝓝 0))
    {q:ℝ}(Q:0 < q):
    Tendsto (fun N↦ 2*SymmetricD3Slope.chargeResponse N (k N) q) atTop
      (𝓝 (2*q*sqrt (1+q^2)/π^2)) ∧
    Tendsto (fun η:ℝ↦ -(2/π)*effective (arsinh q)*DefectScalarAbel.Abel η 1)
      (𝓝[>] 0) (𝓝 (2*q*sqrt (1+q^2)/π^2)):=by
  constructor
  · convert (SymmetricD3Slope.charge_response_limit k K fill Q).const_mul 2 using 1
    ring
  · have J:=separated_position (arsinh q) (2/π) (by norm_num: (1:ℝ)≠0)
    convert J using 1
    unfold effective
    rw [sinh_arsinh,cosh_arsinh]
    ring
#print axioms exact_relative
#print axioms fixed_charge_hessian
#print axioms actual_symbol
#print axioms source_flux_norm
#print axioms independent_Ward_numbers
end AdS5CFT4.Localization.D3OpenResponse
