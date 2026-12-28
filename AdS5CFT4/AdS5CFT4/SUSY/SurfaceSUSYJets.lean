import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import AdS5CFT4.SUSY.SchurIIBMajoranaRRDoublet
/-! Actual Gukov–Witten singular scalar profile on the punctured
transverse plane in Lorentzian N=4 SYM. Classical input
Gomis–Matsuura arXiv:0704.1657 Appendix A; use z=x+iy (the
factor √2 of their complex coordinate is absorbed in residue).
No derivatives of products of distributions at the defect are
postulated. The curvature is zero on the punctured Cartan block;
the monodromy is already separately checked in SurfaceGauge. -/
noncomputable section
open Matrix BigOperators Real Complex
namespace AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY

def zcoord(x y:ℝ):ℂ:=(x:ℂ)+Complex.I*(y:ℂ)
def phi(b z:ℂ):ℂ:=b/z
def phi1(b:ℂ)(x y:ℝ):ℝ:=(phi b (zcoord x y)).re
def phi2(b:ℂ)(x y:ℝ):ℝ:=(phi b (zcoord x y)).im
def grad(b z:ℂ):ℂ:= -(b/z^2)
theorem holo(b z:ℂ)(hz:z≠0):HasDerivAt (phi b) (grad b z) z:=by
 unfold phi grad
 convert (hasDerivAt_const z b).fun_div (hasDerivAt_id' z) hz using 1 <;>simp [div_eq_mul_inv,neg_mul]
lemma dx_complex(x y:ℝ):HasDerivAt (fun r=>zcoord r y) (1:ℂ) x:=by
 have E:HasDerivAt (fun r:ℝ=>(r:ℂ)) (1:ℂ) x:=by
  exact (hasDerivAt_id' x).ofReal_comp
 exact E.add_const _
lemma dy_complex(x y:ℝ):HasDerivAt (fun r=>zcoord x r) Complex.I y:=by
 have E:HasDerivAt (fun r:ℝ=>(r:ℂ)) (1:ℂ) y:=by
  exact (hasDerivAt_id' y).ofReal_comp
 simpa [zcoord] using (E.const_mul Complex.I).const_add (x:ℂ)
lemma holo_jet(b:ℂ)(f:ℝ→ℂ)(v:ℂ)(t:ℝ)(hf:HasDerivAt f v t)(hz:f t≠0):
 HasDerivAt (fun r=>phi b (f r)) (grad b (f t)*v) t:=by
 simpa [Function.comp_def,smul_eq_mul,mul_comm] using (holo b (f t) hz).scomp t hf

theorem actual_CR(b:ℂ)(x y:ℝ)(hz:zcoord x y≠0):
 let d:=grad b (zcoord x y)
 HasDerivAt (fun t=>phi1 b t y) d.re x ∧
 HasDerivAt (fun t=>phi2 b t y) d.im x ∧
 HasDerivAt (fun t=>phi1 b x t) (-d.im) y ∧
 HasDerivAt (fun t=>phi2 b x t) d.re y:=by
 dsimp only
 have E:=holo_jet b (fun t=>zcoord t y) 1 x (dx_complex x y) hz
 rw [mul_one] at E
 have F:=holo_jet b (fun t=>zcoord x t) Complex.I y (dy_complex x y) hz
 constructor
 · simpa [phi1,Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x E)
 constructor
 · simpa [phi2,Function.comp_def] using (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x E)
 constructor
 · simpa [phi1,Function.comp_def,Complex.mul_re,Complex.mul_im] using
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y F)
 · simpa [phi2,Function.comp_def,Complex.mul_re,Complex.mul_im] using
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y F)
lemma grad_nonzero{b z:ℂ}(hb:b≠0)(hz:z≠0):grad b z≠0:=neg_ne_zero.mpr (div_ne_zero hb (pow_ne_zero _ hz))
lemma phi_grad_relation(b z:ℂ)(hz:z≠0): -(z*grad b z)=phi b z:=by
 unfold grad phi
 field_simp [hz]
-- Literal scalar entry of the pre-existing SurfaceGauge.phi; the
-- whole color-matrix module imports all of Mathlib and is not
-- required for this local punctured-plane real derivative.
theorem residue_scaled(b z:ℂ):
 b/((Real.sqrt 2:ℂ)*z)=phi (b/(Real.sqrt 2:ℂ)) z:=by
 rw [phi,div_div]
#print axioms actual_CR
#print axioms phi_grad_relation
#print axioms residue_scaled
end AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
