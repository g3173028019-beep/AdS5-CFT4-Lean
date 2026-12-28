import AdS5CFT4.Moduli.D3UniformShellBesselJets

/-! The literal shell radial operator on its two smooth patches reduces
to the same Bessel equation of order ell+2 on the unit interval.
At the physical shell r=R the minimally coupled scalar has no explicit
delta-function interaction: field and r^5 flux are matched. This is the
specified free probe junction condition, not an assertion about all
string couplings to shell matter. The original shell supplies the
matching geometry, which separates the symmetric and antisymmetric
Bessel profiles into Neumann and Dirichlet at x=1. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell

def besselOp (ell:ℕ) (K x u du ddu : ℝ) : ℝ :=
    x^2*ddu+x*du+(K*x^2-((ell:ℝ)+2)^2)*u

def spectralK (Q R m2 : ℝ) : ℝ := m2*Q/R^2

theorem inside_op {R r : ℝ} (Rp : 0 < R) (rp : 0 < r) (h : r≤R)
    (ell:ℕ) (Q m2 ddu : ℝ) (u du : ℝ→ℝ) :
    shellOp ell Q R m2 r (insideProfile R u r) (insideSlope R u du r)
      (insideCurv R u du ddu r) =
      (r/R)⁻¹^2*besselOp ell (spectralK Q R m2) (r/R) (u (r/R)) (du (r/R)) ddu := by
  unfold shellOp
  rw [inside_warp _ _ _ h]
  unfold insideProfile insideSlope insideCurv inReduced inReducedD inReducedDD besselOp spectralK
  field_simp [rp.ne',Rp.ne'] <;>ring

theorem outside_op {R r : ℝ} (Rp : 0 < R) (rp : 0 < r) (h : R≤r)
    (ell:ℕ) (Q m2 ddu : ℝ) (u du : ℝ→ℝ) :
    shellOp ell Q R m2 r (exteriorProfile R u r) (exteriorSlope R u du r)
      (exteriorCurv R u du ddu r) =
      (R/r)^2*besselOp ell (spectralK Q R m2) (R/r) (u (R/r)) (du (R/r)) ddu := by
  unfold shellOp
  rw [outside_warp _ _ _ h]
  unfold exteriorProfile exteriorSlope exteriorCurv outReduced outReducedD outReducedDD besselOp spectralK
  field_simp [rp.ne',Rp.ne'] <;>ring

theorem inside_shell_values {R : ℝ} (Rp : 0 < R) (u du : ℝ→ℝ) :
    insideProfile R u R=u 1 ∧
    insideSlope R u du R=(du 1-2*u 1)/R := by
  simp [insideProfile,insideSlope,inReduced,inReducedD,Rp.ne']

theorem outside_shell_values {R : ℝ} (Rp : 0 < R) (u du : ℝ→ℝ) :
    exteriorProfile R u R=u 1 ∧
    exteriorSlope R u du R=-(du 1+2*u 1)/R := by
  simp [exteriorProfile,exteriorSlope,outReduced,outReducedD,Rp.ne']
  field_simp [Rp.ne'] <;>ring

theorem physical_matching {R : ℝ} (Rp : 0 < R) (u du v dv : ℝ→ℝ) :
    (insideProfile R u R=exteriorProfile R v R ∧
      R^5*insideSlope R u du R=R^5*exteriorSlope R v dv R) ↔
    (u 1=v 1 ∧ du 1+dv 1=0) := by
  obtain ⟨A,B⟩:=inside_shell_values Rp u du
  obtain ⟨C,D⟩:=outside_shell_values Rp v dv
  rw [A,B,C,D]
  constructor
  · rintro ⟨U,V⟩
    have E:=mul_left_cancel₀ (pow_ne_zero 5 Rp.ne') V
    field_simp [Rp.ne'] at E
    exact ⟨U,by linarith⟩
  · rintro ⟨U,V⟩
    refine ⟨U,?_⟩
    congr 1
    apply (div_eq_div_iff Rp.ne' Rp.ne').2
    rw [U]
    linear_combination R*V

def evenProfile (u v : ℝ→ℝ) (x : ℝ) : ℝ := u x+v x
def oddProfile (u v : ℝ→ℝ) (x : ℝ) : ℝ := u x-v x

theorem actual_even_jet {u v du dv : ℝ→ℝ} {x : ℝ}
    (hu : HasDerivAt u (du x) x) (hv : HasDerivAt v (dv x) x) :
    HasDerivAt (evenProfile u v) (evenProfile du dv x) x := hu.fun_add hv

theorem actual_odd_jet {u v du dv : ℝ→ℝ} {x : ℝ}
    (hu : HasDerivAt u (du x) x) (hv : HasDerivAt v (dv x) x) :
    HasDerivAt (oddProfile u v) (oddProfile du dv x) x := hu.fun_sub hv

theorem even_direct (ell:ℕ)(K x u du ddu v dv ddv : ℝ) :
    besselOp ell K x (u+v) (du+dv) (ddu+ddv) =
      besselOp ell K x u du ddu+besselOp ell K x v dv ddv := by unfold besselOp;ring

theorem odd_direct (ell:ℕ)(K x u du ddu v dv ddv : ℝ) :
    besselOp ell K x (u-v) (du-dv) (ddu-ddv) =
      besselOp ell K x u du ddu-besselOp ell K x v dv ddv := by unfold besselOp;ring

/-- Exact boundary conditions of the actual even/odd combinations. -/
theorem physical_matching_parity {R : ℝ} (Rp : 0 < R) (u du v dv : ℝ→ℝ) :
    (insideProfile R u R=exteriorProfile R v R ∧
      R^5*insideSlope R u du R=R^5*exteriorSlope R v dv R) ↔
    (oddProfile u v 1=0 ∧ evenProfile du dv 1=0) := by
  rw [physical_matching Rp]
  simp [oddProfile,evenProfile,sub_eq_zero]

#print axioms inside_op
#print axioms outside_op
#print axioms physical_matching_parity
end AdS5CFT4.Moduli.UniformShell
