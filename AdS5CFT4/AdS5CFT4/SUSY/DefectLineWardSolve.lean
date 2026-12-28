import AdS5CFT4.SUSY.DefectLineWard
/-! Derive the full identical D1 analytic Ward solution, not
just its substitution. The topological constant follows by
the true real derivative on the connected regular interval. -/
noncomputable section
open Real Set
namespace AdS5CFT4.SUSY.DefectLine
def topo(c0 c1 c2:ℝ→ℝ)(x:ℝ):ℝ:=A c0 c1 c2 x x x
def reduced(c0 c1:ℝ→ℝ)(x:ℝ):ℝ:=x*c0 x+c1 x
def solved(F:ℝ)(f:ℝ→ℝ)(x z w:ℝ):ℝ:=
 F*x^2*(z⁻¹*w⁻¹)+(2/x-z⁻¹-w⁻¹)*f x-x^2*(z⁻¹-x⁻¹)*(w⁻¹-x⁻¹)*deriv f x
theorem topo_jet(c0 c1 c2:ℝ→ℝ){x:ℝ}(hx:x≠0)(h0:DifferentiableAt ℝ c0 x)
 (h1:DifferentiableAt ℝ c1 x)(h2:DifferentiableAt ℝ c2 x):
 HasDerivAt (topo c0 c1 c2) (p0 c0 c1 x/x^2+p1 c1 c2 x/x^3) x:=by
 have R:HasDerivAt (fun t:ℝ=>t⁻¹) (-1/x^2) x:=by simpa [div_eq_mul_inv] using (hasDerivAt_inv hx)
 have H:=(h0.hasDerivAt.add ((h1.hasDerivAt.mul R).const_mul 2)).add (h2.hasDerivAt.mul (R.pow 2))
 convert H using 1
 · funext t;unfold topo A;simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply];ring
 · unfold p0 p1
   simp only [Pi.pow_apply,id_eq,Nat.reduceSub,pow_one]
   field_simp [hx]
   <;>ring
theorem reduced_jet(c0 c1:ℝ→ℝ){x:ℝ}(hx:x≠0)(h0:DifferentiableAt ℝ c0 x)
 (h1:DifferentiableAt ℝ c1 x)(W:p0 c0 c1 x=0):
 HasDerivAt (reduced c0 c1) (c0 x+2*c1 x/x) x:=by
 have H:=((hasDerivAt_id x).mul h0.hasDerivAt).add h1.hasDerivAt
 convert H using 1
 · rfl
 · unfold p0 at W
   simp only [id_eq,one_mul]
   field_simp [hx]
   linear_combination -W
theorem pointwise_reconstruction(c0 c1 c2:ℝ→ℝ){x:ℝ}(hx:x≠0)
 (h0:DifferentiableAt ℝ c0 x)(h1:DifferentiableAt ℝ c1 x)(W:p0 c0 c1 x=0)(z w:ℝ):
 A c0 c1 c2 x z w=solved (topo c0 c1 c2 x) (reduced c0 c1) x z w:=by
 rw [solved,(reduced_jet c0 c1 hx h0 h1 W).deriv]
 unfold topo A reduced
 field_simp [hx]
 <;>ring
theorem topological_constant(c0 c1 c2:ℝ→ℝ)
 (h0:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ c0 x)(h1:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ c1 x)
 (h2:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ c2 x)(H:∀x∈Ioo (0:ℝ) 1,WardAt c0 c1 c2 x):
 ∃F:ℝ,∀x∈Ioo (0:ℝ) 1,topo c0 c1 c2 x=F:=by
 have DT:∀x∈Ioo (0:ℝ) 1,HasDerivAt (topo c0 c1 c2) 0 x:=by
  intro x hx
  obtain ⟨X,Y⟩:=(ward_iff_coeffs c0 c1 c2 hx.1.ne' (h0 x hx) (h1 x hx) (h2 x hx)).mp (H x hx)
  have E:=topo_jet c0 c1 c2 hx.1.ne' (h0 x hx) (h1 x hx) (h2 x hx)
  simpa [X,Y] using E
 exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) 1).isPreconnected
  (fun x hx=>(DT x hx).differentiableAt.differentiableWithinAt) (fun x hx=>(DT x hx).deriv)

theorem full_Ward_solution(c0 c1 c2:ℝ→ℝ)
 (h0:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ c0 x)(h1:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ c1 x)
 (h2:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ c2 x)(H:∀x∈Ioo (0:ℝ) 1,WardAt c0 c1 c2 x):
 ∃F:ℝ,∀x∈Ioo (0:ℝ) 1,∀ z w:ℝ,A c0 c1 c2 x z w=solved F (reduced c0 c1) x z w:=by
 obtain ⟨F,hF⟩:=topological_constant c0 c1 c2 h0 h1 h2 H
 refine ⟨F,fun x hx z w=>?_⟩
 have P:=(ward_iff_coeffs c0 c1 c2 hx.1.ne' (h0 x hx) (h1 x hx) (h2 x hx)).mp (H x hx)
 rw [pointwise_reconstruction c0 c1 c2 hx.1.ne' (h0 x hx) (h1 x hx) P.1 z w,hF x hx]

/-- The only arbitrary function remaining lives in the two
independently differentiated coefficients; it is uniquely read
from the original three-structure data. -/
def out0(f:ℝ→ℝ)(x:ℝ):ℝ:=2*f x/x-deriv f x
def out1(f:ℝ→ℝ)(x:ℝ):ℝ:=-f x+x*deriv f x
def out2(F:ℝ)(f:ℝ→ℝ)(x:ℝ):ℝ:=x^2*(F-deriv f x)
lemma solved_coeffs(F:ℝ)(f:ℝ→ℝ){x:ℝ}(hx:x≠0)(z w:ℝ):
 solved F f x z w=A (out0 f) (out1 f) (out2 F f) x z w:=by
 unfold solved A out0 out1 out2
 field_simp [hx]
 <;>ring
lemma solved_read_top(F:ℝ)(f:ℝ→ℝ){x:ℝ}(hx:x≠0):topo (out0 f) (out1 f) (out2 F f) x=F:=by
 rw [topo,←solved_coeffs F f hx]
 unfold solved
 field_simp [hx]
 <;>ring
lemma solved_read_f(f:ℝ→ℝ){x:ℝ}(hx:x≠0):reduced (out0 f) (out1 f) x=f x:=by
 unfold reduced out0 out1
 field_simp [hx]
 <;>ring

#print axioms topo_jet
#print axioms reduced_jet
#print axioms full_Ward_solution
#print axioms solved_read_top
#print axioms solved_read_f
end AdS5CFT4.SUSY.DefectLine
