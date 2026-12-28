import AdS5CFT4.Protected.GiantBIHopfHamilton

/-! The full fixed-probe nonlinear gauge equation, not just the
restricted ansatz variation. In the original physical round frame
all three displacement and magnetic-response components have been
measured. The Hopf form is a spatial curl eigenform and divergence
free; hence the genuine constitutive Euler equation and Bianchi
identity close on this nonlinear two-dimensional phase space. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantBI
open GiantFluct AdS4CFT3.OneLoop.Frame
open Complex Quaternion
open scoped Quaternion Classical

def actualD(p:ℝ→ℝ)(t:ℝ):VecField:=hopf (p t)
def actualB(a:ℝ→ℝ)(t:ℝ):TwoBody:=hodgeBody (hopf (-2*a t))
def actualE(a p:ℝ→ℝ)(t:ℝ):VecField:=hopf (velocity (a t) (p t))
def actualH(a p:ℝ→ℝ)(t:ℝ):TwoBody:=hodgeBody (hopf (magResponse (a t) (p t)))

theorem physical_Bianchi(a p:ℝ→ℝ)(t:ℝ)(ha:HasDerivAt a (velocity (a t) (p t)) t)(i j:Fin 3)(q:H):
 HasDerivAt (fun s=>actualB a s i j q) (bodyExterior (actualE a p t) i j q) t:=by
 have H:=ha.const_mul (-2)
 have J:=ha.const_mul 2
 rw [actualE,actual_hopf_exterior]
 fin_cases i <;>fin_cases j <;>
  simp [actualB,hodgeBody,hopf,axis] <;>
  first | exact hasDerivAt_const _ _ |
    (simpa [mul_comm] using H.ofReal_comp) |
    (simpa [mul_comm] using J.ofReal_comp)

/-- Pointwise Gauss law and all three Ampere components. -/
theorem original_nonlinear_Euler(a p:ℝ→ℝ)(t:ℝ)
 (hp:HasDerivAt p (force (a t) (p t)) t)(q:H)(i:Fin 3):
 bodyDiv (actualD p t) q=0 ∧
 deriv (fun s=>actualD p s i q) t+bodyCodiff (actualH a p t) i q=0:=by
 refine ⟨actual_hopf_div _ _,?_⟩
 rw [actualH,actual_hopf_codiff]
 have E:deriv (fun s=>actualD p s i q) t=hopf (force (a t) (p t)) i q:=
  (actual_hopf_time p t _ hp i q).deriv
 rw [E]
 fin_cases i <;>simp [hopf,axis,force] <;>ring

theorem actual_potential(a p:ℝ→ℝ)(t:ℝ)(ha:HasDerivAt a (velocity (a t) (p t)) t)(i:Fin 3)(q:H):
 HasDerivAt (fun s=>hopf (a s) i q) (actualE a p t i q) t ∧
 bodyExterior (hopf (a t))=actualB a t:=by
 exact ⟨actual_hopf_time a t _ ha i q,actual_hopf_exterior _⟩

theorem actual_energy_conservation(a p:ℝ→ℝ)(t:ℝ)
 (ha:HasDerivAt a (velocity (a t) (p t)) t)
 (hp:HasDerivAt p (force (a t) (p t)) t):
 HasDerivAt (fun s=>energy (a s) (p s)) 0 t:=by
 have H:=((((ha.pow 2).const_mul 4).const_add 1).add (hp.pow 2)).sqrt
   (show 1+4*(a t)^2+(p t)^2≠0 by positivity)
 apply H.congr_deriv
 unfold velocity force magResponse
 field_simp [(energy_pos (a t) (p t)).ne'] <;>ring

#print axioms physical_Bianchi
#print axioms original_nonlinear_Euler
#print axioms actual_energy_conservation
end AdS5CFT4.Protected.GiantBI
