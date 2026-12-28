import AdS5CFT4.Localization.MUVIntegrated
import AdS5CFT4.Localization.MUVJetBounds
/-! # Genuine under-the-radial-integral differentiation for arbitrary rank
Both partial derivatives have a Gaussian majorant uniform in a
positive-height neighborhood. The zero lattice vector is handled
separately as a genuine constant, including the weight-zero term.
-/
noncomputable section
open Complex Real UpperHalfPlane Matrix EisensteinSeries MeasureTheory Filter Set
open scoped MatrixGroups UpperHalfPlane Topology ComplexConjugate
namespace AdS5CFT4.Localization.MUV
open IIBR4Lattice DGWLattice DGWRankLattice DGWRankPolynomial

def radialXY(n w:ℕ)(v:Lattice)(x y:ℝ):ℂ:=
    ∫t in Ioi (0:ℝ),(B n t:ℂ)*cell w (v 1) (v 0) t x y
def radialX(n w:ℕ)(v:Lattice)(x y:ℝ):ℂ:=
    ∫t in Ioi (0:ℝ),(B n t:ℂ)*jetX w (v 1) (v 0) t x y
def radialY(n w:ℕ)(v:Lattice)(x y:ℝ):ℂ:=
    ∫t in Ioi (0:ℝ),(B n t:ℂ)*jetY w (v 1) (v 0) t x y

theorem radial_real(n w:ℕ)(v:Lattice)(x y:ℝ)(Y:0 < y):
    radialXY n w v x y=radial n w (point x y Y) v:=by
  unfold radialXY radial integrand
  simp_rw [cell_real];rfl

theorem zero_cell(w:ℕ)(t x y:ℝ):cell w 0 0 t x y=if w=0 then 1 else 0:=by
  cases w with
  | zero => simp [cell,L,chi,plus,minus]
  | succ w => simp [cell,L,chi,plus,minus]
theorem zero_jetX(w:ℕ)(t x y:ℝ):jetX w 0 0 t x y=0:=by
  simp [jetX,jet,L,chi,plus,minus,LX,chiX]
theorem zero_jetY(w:ℕ)(t x y:ℝ):jetY w 0 0 t x y=0:=by
  simp [jetY,jet,L,chi,plus,minus,LY,chiY]
theorem radial_zero(n w:ℕ)(x y:ℝ):
    radialXY n w 0 x y=(if w=0 then 1 else 0)*(∫t in Ioi (0:ℝ),B n t:ℝ):=by
  unfold radialXY
  simp_rw [Pi.zero_apply,Int.cast_zero,zero_cell]
  rw [integral_mul_const,integral_complex_ofReal];ring
theorem radialX_zero(n w:ℕ)(x y:ℝ):radialX n w 0 x y=0:=by
  unfold radialX;simp [zero_jetX]
theorem radialY_zero(n w:ℕ)(x y:ℝ):radialY n w 0 x y=0:=by
  unfold radialY;simp [zero_jetY]

def localCoeff(n w:ℕ)(y:ℝ):ℝ:=coefficientMass n*(2*jetBound w/y)
theorem localCoeff_nonneg(n w:ℕ){y:ℝ}(Y:0 < y):0 ≤ localCoeff n w y:=
  mul_nonneg (mass_nonneg n) (div_nonneg (mul_nonneg (by norm_num) (jetBound_nonneg w)) Y.le)
def dom(n w:ℕ)(v:Lattice)(x y:ℝ)(t:ℝ):ℝ:=localCoeff n w y*(t*Real.exp (-Q (v 1) (v 0) t x y/12))
theorem dom_real(n w:ℕ)(v:Lattice)(x y:ℝ)(Y:0 < y)(t:ℝ):
    dom n w v x y t=localCoeff n w y*(t*Real.exp (-(cost (point x y Y) v/12)*t)):=by
  unfold dom
  have H:=cost_real (point x y Y) v t
  change cost (point x y Y) v*t=Q (v 1) (v 0) t x y at H
  rw [←H];ring_nf
theorem dom_int(n w:ℕ)(v:Lattice)(V:v≠0)(x y:ℝ)(Y:0 < y):
    IntegrableOn (dom n w v x y) (Ioi (0:ℝ)):=by
  change IntegrableOn (fun t↦dom n w v x y t) _
  simp_rw [dom_real n w v x y Y]
  exact (gamma_i (show 0<cost (point x y Y) v/12 from by have :=cost_ne (point x y Y) v V;positivity)).const_mul _
theorem dom_read(n w:ℕ)(v:Lattice)(V:v≠0)(x y:ℝ)(Y:0 < y):
    (∫t in Ioi (0:ℝ),dom n w v x y t)=144*localCoeff n w y/(cost (point x y Y) v)^2:=by
  simp_rw [dom_real n w v x y Y]
  rw [integral_const_mul,igamma (show 0<cost (point x y Y) v/12 from by have :=cost_ne (point x y Y) v V;positivity)]
  ring

theorem x_local {n:ℕ}(N:2≤n)(w:ℕ)(v:Lattice)(x y a t:ℝ)(Y:0 < y)(A:|a-x| <y/2)(T:0 ≤ t):
    ‖(B n t:ℂ)*jetX w (v 1) (v 0) t a y‖≤dom n w v x y t:=by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc _≤coefficientMass n*t*(2*jetBound w/y*Real.exp (-Q (v 1) (v 0) t x y/12)):=
          mul_le_mul (B_linear N T) (jetX_local _ _ _ _ _ _ _ T Y A)
            (norm_nonneg _) (mul_nonneg (mass_nonneg _) T)
       _=_:=by unfold dom localCoeff;ring

theorem y_local {n:ℕ}(N:2≤n)(w:ℕ)(v:Lattice)(x y b t:ℝ)(Y:0 < y)(B0:|b-y| <y/2)(T:0 ≤ t):
    ‖(B n t:ℂ)*jetY w (v 1) (v 0) t x b‖≤dom n w v x y t:=by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc _≤coefficientMass n*t*(2*jetBound w/y*Real.exp (-Q (v 1) (v 0) t x y/12)):=
          mul_le_mul (B_linear N T) (jetY_local _ _ _ _ _ _ _ T Y B0)
            (norm_nonneg _) (mul_nonneg (mass_nonneg _) T)
       _=_:=by unfold dom localCoeff;ring

theorem x_int {n:ℕ}(N:2≤n)(w:ℕ)(v:Lattice)(x y a:ℝ)(Y:0 < y)(A:|a-x| <y/2):
    IntegrableOn (fun t↦(B n t:ℂ)*jetX w (v 1) (v 0) t a y) (Ioi (0:ℝ)):=by
  by_cases V:v=0
  · subst v;simp [zero_jetX]
  apply (dom_int n w v V x y Y).mono'
  · apply Measurable.aestronglyMeasurable;unfold B jetX jet LX chiX L chi scale plus minus;fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  exact x_local N w v x y a t Y A T.out.le

theorem y_int {n:ℕ}(N:2≤n)(w:ℕ)(v:Lattice)(x y b:ℝ)(Y:0 < y)(B0:|b-y| <y/2):
    IntegrableOn (fun t↦(B n t:ℂ)*jetY w (v 1) (v 0) t x b) (Ioi (0:ℝ)):=by
  by_cases V:v=0
  · subst v;simp [zero_jetY]
  apply (dom_int n w v V x y Y).mono'
  · apply Measurable.aestronglyMeasurable;unfold B jetY jet LY chiY L chi scale plus minus;fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  exact y_local N w v x y b t Y B0 T.out.le

theorem xy_int {n:ℕ}(N:2≤n)(w:ℕ)(v:Lattice)(x y:ℝ)(Y:0 < y):
    IntegrableOn (fun t↦(B n t:ℂ)*cell w (v 1) (v 0) t x y) (Ioi (0:ℝ)):=by
  have H:=MUV.integrable N w (point x y Y) v
  unfold integrand at H
  simp_rw [cell_real] at H
  exact H

theorem x_deriv {n:ℕ}(N:2≤n)(w:ℕ)(v:Lattice)(x y:ℝ)(Y:0 < y):
    HasDerivAt (fun u↦radialXY n w v u y) (radialX n w v x y) x:=by
  by_cases V:v=0
  · subst v;simp_rw [radial_zero,radialX_zero];exact hasDerivAt_const _ _
  have M(a:ℝ):Measurable (fun t↦(B n t:ℂ)*cell w (v 1) (v 0) t a y):=by
    unfold B cell L chi scale plus minus;fun_prop
  have O:Ioo (x-y/2) (x+y/2)∈𝓝 x:=Ioo_mem_nhds (by linarith) (by linarith)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun a t↦(B n t:ℂ)*cell w (v 1) (v 0) t a y)
    (F':=fun a t↦(B n t:ℂ)*jetX w (v 1) (v 0) t a y)
    O (Eventually.of_forall (fun a↦(M a).aestronglyMeasurable))
    (xy_int N w v x y Y)
    (x_int N w v x y x Y (by simpa using (show 0<y/2 by positivity))).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T a A
        exact x_local N w v x y a t Y (abs_lt.mpr ⟨by linarith [A.1],by linarith [A.2]⟩) T.out.le)
    (dom_int n w v V x y Y)
    (Eventually.of_forall (fun t a _↦(cell_x w (v 1) (v 0) t a y).const_mul (B n t:ℂ)))).2

theorem y_deriv {n:ℕ}(N:2≤n)(w:ℕ)(v:Lattice)(x y:ℝ)(Y:0 < y):
    HasDerivAt (radialXY n w v x) (radialY n w v x y) y:=by
  by_cases V:v=0
  · subst v;change HasDerivAt (fun b↦radialXY n w 0 x b) _ y
    simp_rw [radial_zero,radialY_zero];exact hasDerivAt_const _ _
  have M(b:ℝ):Measurable (fun t↦(B n t:ℂ)*cell w (v 1) (v 0) t x b):=by
    unfold B cell L chi scale plus minus;fun_prop
  have O:Ioo (y-y/2) (y+y/2)∈𝓝 y:=Ioo_mem_nhds (by linarith) (by linarith)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun b t↦(B n t:ℂ)*cell w (v 1) (v 0) t x b)
    (F':=fun b t↦(B n t:ℂ)*jetY w (v 1) (v 0) t x b)
    O (Eventually.of_forall (fun b↦(M b).aestronglyMeasurable))
    (xy_int N w v x y Y)
    (y_int N w v x y y Y (by simpa using (show 0<y/2 by positivity))).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T b Bb
        exact y_local N w v x y b t Y (abs_lt.mpr ⟨by linarith [Bb.1],by linarith [Bb.2]⟩) T.out.le)
    (dom_int n w v V x y Y)
    (Eventually.of_forall (fun t b Bb↦(cell_y w (v 1) (v 0) t x b (by linarith [Bb.1])).const_mul (B n t:ℂ)))).2

theorem radialX_bound {n:ℕ}(N:2≤n)(w:ℕ)(v:Lattice)(x y a:ℝ)(Y:0 < y)(A:|a-x| <y/2):
    ‖radialX n w v a y‖≤144*localCoeff n w y/(cost (point x y Y) v)^2:=by
  by_cases V:v=0
  · subst v;rw [radialX_zero,norm_zero];exact div_nonneg (mul_nonneg (by norm_num) (localCoeff_nonneg _ _ Y)) (sq_nonneg _)
  unfold radialX
  apply (norm_integral_le_integral_norm _).trans
  rw [←dom_read n w v V x y Y]
  apply integral_mono_ae (x_int N w v x y a Y A).norm (dom_int n w v V x y Y)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  exact x_local N w v x y a t Y A T.out.le
theorem radialY_bound {n:ℕ}(N:2≤n)(w:ℕ)(v:Lattice)(x y b:ℝ)(Y:0 < y)(B0:|b-y| <y/2):
    ‖radialY n w v x b‖≤144*localCoeff n w y/(cost (point x y Y) v)^2:=by
  by_cases V:v=0
  · subst v;rw [radialY_zero,norm_zero];exact div_nonneg (mul_nonneg (by norm_num) (localCoeff_nonneg _ _ Y)) (sq_nonneg _)
  unfold radialY
  apply (norm_integral_le_integral_norm _).trans
  rw [←dom_read n w v V x y Y]
  apply integral_mono_ae (y_int N w v x y b Y B0).norm (dom_int n w v V x y Y)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  exact y_local N w v x y b t Y B0 T.out.le
#print axioms x_deriv
#print axioms y_deriv
#print axioms radialX_bound
#print axioms radialY_bound
end AdS5CFT4.Localization.MUV
