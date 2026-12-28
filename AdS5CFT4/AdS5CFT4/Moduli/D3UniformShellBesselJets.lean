import AdS5CFT4.Moduli.D3UniformShellWave

/-! Two actual radial coordinate transformations with all real first
and second derivative jets. Inside use x=r/R and phi=u(x)/x²;
outside x=R/r and phi=x²u(x). Exposed derivatives are those of the
true functions, not formal substitution symbols. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell

def inReduced (u : ℝ→ℝ) (x : ℝ) : ℝ := u x/x^2
def inReducedD (u du : ℝ→ℝ) (x : ℝ) : ℝ := du x/x^2-2*u x/x^3
def inReducedDD (u du : ℝ→ℝ) (ddu x : ℝ) : ℝ :=
  ddu/x^2-4*du x/x^3+6*u x/x^4

def outReduced (u : ℝ→ℝ) (x : ℝ) : ℝ := x^2*u x
def outReducedD (u du : ℝ→ℝ) (x : ℝ) : ℝ := 2*x*u x+x^2*du x
def outReducedDD (u du : ℝ→ℝ) (ddu x : ℝ) : ℝ :=
  2*u x+4*x*du x+x^2*ddu

theorem inReduced_jet {u du : ℝ→ℝ} {x : ℝ} (xn : x≠0) (h : HasDerivAt u (du x) x) :
    HasDerivAt (inReduced u) (inReducedD u du x) x := by
  apply (h.div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 xn)).congr_deriv
  unfold inReducedD
  simp only [Pi.pow_apply,id_eq]
  field_simp [xn] <;>ring

theorem inReduced_second {u du : ℝ→ℝ} {x ddu : ℝ} (xn : x≠0)
    (h : HasDerivAt u (du x) x) (hh : HasDerivAt du ddu x) :
    HasDerivAt (inReducedD u du) (inReducedDD u du ddu x) x := by
  have A := hh.div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 xn)
  have B := (h.const_mul 2).div ((hasDerivAt_id x).pow 3) (pow_ne_zero 3 xn)
  apply (A.fun_sub B).congr_deriv
  unfold inReducedDD
  simp only [Pi.pow_apply,id_eq]
  field_simp [xn] <;>ring

theorem outReduced_jet {u du : ℝ→ℝ} {x : ℝ} (h : HasDerivAt u (du x) x) :
    HasDerivAt (outReduced u) (outReducedD u du x) x := by
  apply (((hasDerivAt_id x).pow 2).mul h).congr_deriv
  unfold outReducedD
  simp <;>ring

theorem outReduced_second {u du : ℝ→ℝ} {x ddu : ℝ}
    (h : HasDerivAt u (du x) x) (hh : HasDerivAt du ddu x) :
    HasDerivAt (outReducedD u du) (outReducedDD u du ddu x) x := by
  have A:=((hasDerivAt_id x).const_mul 2).mul h
  have B:=((hasDerivAt_id x).pow 2).mul hh
  apply (A.fun_add B).congr_deriv
  unfold outReducedDD
  simp <;>ring

def insideProfile (R : ℝ) (u : ℝ→ℝ) (r : ℝ) : ℝ := inReduced u (r/R)
def insideSlope (R : ℝ) (u du : ℝ→ℝ) (r : ℝ) : ℝ := inReducedD u du (r/R)/R
def insideCurv (R : ℝ) (u du : ℝ→ℝ) (ddu r : ℝ) : ℝ := inReducedDD u du ddu (r/R)/R^2

theorem inside_first {R r : ℝ} (Rp:0<R) (rp:0<r) {u du : ℝ→ℝ}
    (h : HasDerivAt u (du (r/R)) (r/R)) :
    HasDerivAt (insideProfile R u) (insideSlope R u du r) r := by
  have D := ((inReduced_jet (div_ne_zero rp.ne' Rp.ne') h).comp r
    ((hasDerivAt_id r).div_const R))
  apply D.congr_deriv
  unfold insideSlope
  ring

theorem inside_second {R r : ℝ} (Rp:0<R) (rp:0<r) {u du : ℝ→ℝ} {ddu : ℝ}
    (h : HasDerivAt u (du (r/R)) (r/R)) (hh : HasDerivAt du ddu (r/R)) :
    HasDerivAt (insideSlope R u du) (insideCurv R u du ddu r) r := by
  have D := ((inReduced_second (div_ne_zero rp.ne' Rp.ne') h hh).comp r
    ((hasDerivAt_id r).div_const R)).div_const R
  apply D.congr_deriv
  unfold insideCurv
  ring

def exteriorProfile (R : ℝ) (u : ℝ→ℝ) (r : ℝ) : ℝ := outReduced u (R/r)
def exteriorSlope (R : ℝ) (u du : ℝ→ℝ) (r : ℝ) : ℝ :=
  (-R/r^2)*outReducedD u du (R/r)
def exteriorCurv (R : ℝ) (u du : ℝ→ℝ) (ddu r : ℝ) : ℝ :=
  (2*R/r^3)*outReducedD u du (R/r)+(R/r^2)^2*outReducedDD u du ddu (R/r)

theorem inverse_radius_jet (R : ℝ) {r : ℝ} (rn : r≠0) :
    HasDerivAt (fun x : ℝ ↦ R/x) (-R/r^2) r := by
  simpa using! (hasDerivAt_const r R).div (hasDerivAt_id r) rn

theorem inverse_slope_jet (R : ℝ) {r : ℝ} (rn : r≠0) :
    HasDerivAt (fun x : ℝ ↦ -R/x^2) (2*R/r^3) r := by
  apply ((hasDerivAt_const r (-R)).div ((hasDerivAt_id r).pow 2)
    (pow_ne_zero 2 rn)).congr_deriv
  simp only [Pi.pow_apply,id_eq]
  field_simp [rn] <;>ring

theorem exterior_first {R r : ℝ} (rp:0<r) {u du : ℝ→ℝ}
    (h : HasDerivAt u (du (R/r)) (R/r)) :
    HasDerivAt (exteriorProfile R u) (exteriorSlope R u du r) r := by
  have D := (outReduced_jet h).comp r (inverse_radius_jet R rp.ne')
  apply D.congr_deriv
  unfold exteriorSlope
  ring

theorem exterior_second {R r : ℝ} (rp:0<r) {u du : ℝ→ℝ} {ddu : ℝ}
    (h : HasDerivAt u (du (R/r)) (R/r)) (hh : HasDerivAt du ddu (R/r)) :
    HasDerivAt (exteriorSlope R u du) (exteriorCurv R u du ddu r) r := by
  have D := (outReduced_second h hh).comp r (inverse_radius_jet R rp.ne')
  apply ((inverse_slope_jet R rp.ne').mul D).congr_deriv
  unfold exteriorCurv
  simp only [Function.comp_apply]
  ring

#print axioms inside_first
#print axioms inside_second
#print axioms exterior_first
#print axioms exterior_second
end AdS5CFT4.Moduli.UniformShell
