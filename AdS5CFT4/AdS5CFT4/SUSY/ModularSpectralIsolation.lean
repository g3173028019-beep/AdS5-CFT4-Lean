import AdS5CFT4.SUSY.ModularSpectralTangent
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Separation.Hausdorff

/-! Selected finite-coupling nonprotected spectral Ward.
Physical input: exact local spectral-set S-duality for the
specified global-form identification of local operators.
An isolated continuous branch in a finite local packet cannot
be silently permuted through the fixed point. No claim of
isolation of Konishi at either point or exact spectrum. -/
noncomputable section
namespace AdS5CFT4.SUSY.ModularSpectrum
open Filter Set
open scoped Topology

/-- A finite continuous spectral packet separated at the
chosen fixed point. Only set-valued duality, not a priori
individual operator duality, is required locally. -/
theorem local_branch {ι:Type*}[Finite ι](Δ:ι→ℂ→ℝ)(i:ι)
    (M:ℂ→ℂ)(z₀:ℂ)(fixed:M z₀=z₀)
    (CM:ContinuousAt M z₀)(CD:∀j,ContinuousAt (Δ j) z₀)
    (isolated:∀j,j≠i→Δ i z₀≠Δ j z₀)
    (W:∀ᶠ z in 𝓝 z₀,∃j,Δ i (M z)=Δ j z):
    Δ i∘M =ᶠ[𝓝 z₀] Δ i :=by
  have C:ContinuousAt (Δ i∘M) z₀:=by
    have A:ContinuousAt (Δ i) (M z₀):=by rw [fixed];exact CD i
    exact A.comp CM
  have E:∀ᶠ z in 𝓝 z₀,∀j,j≠i→Δ i (M z)≠Δ j z:=by
    rw [eventually_all]
    intro j
    by_cases H:j=i
    · exact Filter.Eventually.of_forall (by simp [H])
    · have N:(Δ i∘M) z₀≠Δ j z₀:=by simpa [fixed] using isolated j H
      exact ((C.ne_iff_eventually_ne (CD j)).1 N).mono (fun z h _=>h)
  filter_upwards [W,E] with z hz ez
  obtain ⟨j,hj⟩:=hz
  by_cases H:j=i
  · subst j;exact hj
  · exact False.elim (ez j H hj)

theorem stationary {c:ℝ}{z₀:ℂ}(H:z₀+(c:ℂ)≠0)
    (fixed:mob c z₀=z₀)(nontrivial:slope c z₀≠1)
    (F:ℂ→ℝ)(G:ℂ→L[ℝ]ℝ)(D:HasFDerivAt F G z₀)
    (W:F∘mob c =ᶠ[𝓝 z₀] F):G=0:=by
  have E:HasFDerivAt F G (mob c z₀):=by rw [fixed];exact D
  have J:HasFDerivAt (F∘mob c) (G.comp (tangent c z₀)) z₀:=
    E.comp z₀ (actual_real_jet H)
  have I:=(J.congr_of_eventuallyEq W.symm).unique D
  apply ContinuousLinearMap.ext
  intro w
  let v:ℂ:=(slope c z₀-1)⁻¹*w
  have A:G (slope c z₀*v)=G v:=
    congrArg (fun L:ℂ→L[ℝ]ℝ=>L v) I
  have B:(slope c z₀-1)*v=w:=by
    dsimp [v]
    rw [←mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr nontrivial),one_mul]
  have Q:G w=0:=by
    rw [←B,sub_mul,one_mul,map_sub,A,sub_self]
  exact Q

theorem S_stationary (F:ℂ→ℝ)(G:ℂ→L[ℝ]ℝ)(D:HasFDerivAt F G Complex.I)
    (W:F∘mob 0 =ᶠ[𝓝 Complex.I] F):G=0:=by
  apply stationary (denominator_ne (by norm_num)) S_fixed _ F G D W
  rw [S_slope];norm_num

theorem STinv_stationary (F:ℂ→ℝ)(G:ℂ→L[ℝ]ℝ)(D:HasFDerivAt F G rho)
    (W:F∘mob (-1) =ᶠ[𝓝 rho] F):G=0:=by
  apply stationary (denominator_ne rho_upper) STinv_fixed _ F G D W
  rw [STinv_slope]
  intro H
  have Z:=congrArg Complex.re H
  simp [rho_re] at Z <;>norm_num at Z

#print axioms local_branch
#print axioms S_stationary
#print axioms STinv_stationary
end AdS5CFT4.SUSY.ModularSpectrum
