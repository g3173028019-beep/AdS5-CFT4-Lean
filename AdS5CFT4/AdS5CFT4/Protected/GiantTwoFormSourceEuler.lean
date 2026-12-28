import AdS5CFT4.Protected.GiantTwoFormSourceAction
/-! Original fixed-probe Maxwell equations with independent NS and
RR pulled-back two-forms. The measured constitutive response retains
all three body-axis components, not just a restriction of the
action to a presumed solution. The signed spatial curl is justified
by the actual quaternion coframe exterior/codifferential. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantTwoForm
open GiantFluct GiantBI AdS4CFT3.OneLoop.Frame
open Quaternion Complex
open scoped Quaternion Classical

theorem actual_velocity_variation(y f v b β c γ:ℝ):
 HasDerivAt (fun δ=>quadratic y f (v+δ) b β c γ) (y*(v+b)-2*γ) 0:=by
 have E:=(((hasDerivAt_id (0:ℝ)).const_add (v+b)).pow 2).const_mul (y/2)
 have W:=((hasDerivAt_id (0:ℝ)).const_add (v+b)).const_mul (-2*γ)
 convert (E.add W).const_add (-(y*4*(f+β)^2/2)-2*c*(f+β)) using 1
 · funext δ;simp [quadratic,Pi.add_apply,Pi.pow_apply,id_eq] <;>ring
 · simp;ring

theorem actual_potential_variation(y f v b β c γ:ℝ):
 HasDerivAt (fun δ=>quadratic y (f+δ) v b β c γ) (-4*y*(f+β)-2*c) 0:=by
 have E:=(((hasDerivAt_id (0:ℝ)).const_add (f+β)).pow 2).const_mul (-2*y)
 have W:=((hasDerivAt_id (0:ℝ)).const_add (f+β)).const_mul (-2*c)
 convert (E.add W).const_add (y*(v+b)^2/2-2*γ*(v+b)) using 1
 · funext δ;simp [quadratic,Pi.add_apply,Pi.pow_apply,id_eq] <;>ring
 · simp;ring

def electric(y v b γ:ℝ):VecField:=hopf (y*(v+b)-2*γ)
def magnetic(y f β c:ℝ):TwoBody:=hodgeBody (hopf (-2*y*(f+β)-c))
def shiftedElectric(v b:ℝ):VecField:=hopf (v+b)
def shiftedMagnetic(f β:ℝ):TwoBody:=hodgeBody (hopf (-2*(f+β)))

theorem actual_gauss(y v b γ:ℝ)(q:H):bodyDiv (electric y v b γ) q=0:=
 actual_hopf_div _ _

theorem actual_ampere(y:ℝ)(v b γ:ℝ→ℝ)(f β c w b1 γ1 t:ℝ)
 (hv:HasDerivAt v w t)(hb:HasDerivAt b b1 t)(hg:HasDerivAt γ γ1 t)(i:Fin 3)(q:H):
 deriv (fun s=>electric y (v s) (b s) (γ s) i q) t+
 bodyCodiff (magnetic y f β c) i q=
 hopf (y*(w+b1)+4*y*(f+β)+2*(c-γ1)) i q:=by
 have D:HasDerivAt (fun s=>y*(v s+b s)-2*γ s) (y*(w+b1)-2*γ1) t:=
   ((hv.add hb).const_mul y).sub (hg.const_mul 2)
 have E:=actual_hopf_time _ _ _ D i q
 change deriv (fun s=>hopf (y*(v s+b s)-2*γ s) i q) t+_ = _
 rw [E.deriv,magnetic,actual_hopf_codiff]
 fin_cases i <;>simp [hopf,GiantBI.axis] <;>ring

theorem actual_sourced_bianchi(f β:ℝ→ℝ)(v β1 b t:ℝ)
 (hf:HasDerivAt f v t)(hβ:HasDerivAt β β1 t)(i j:Fin 3)(q:H):
 deriv (fun s=>shiftedMagnetic (f s) (β s) i j q) t-
 bodyExterior (shiftedElectric v b) i j q=
 hodgeBody (hopf (-2*(β1-b))) i j q:=by
 have D:=((hf.add hβ).const_mul (-2))
 have E:HasDerivAt (fun s=>shiftedMagnetic (f s) (β s) i j q)
   (hodgeBody (hopf (-2*(v+β1))) i j q) t:=by
   fin_cases i <;>fin_cases j <;>simp [shiftedMagnetic,hodgeBody,hopf,GiantBI.axis] <;>
   first | exact hasDerivAt_const _ _ | (simpa [Pi.add_apply] using D.ofReal_comp) | (simpa [Pi.add_apply] using ((hf.add hβ).const_mul 2).ofReal_comp)
 rw [E.deriv,shiftedElectric,actual_hopf_exterior]
 fin_cases i <;>fin_cases j <;>simp [hodgeBody,hopf,GiantBI.axis] <;>ring

theorem source_drive_equivalent{y:ℝ}(hy:0<y)(f w b1 β c γ1 β2:ℝ):
 y*(w+b1)+4*y*(f+β)+2*(c-γ1)=0↔
 (w+β2)+4*(f+β)=(β2-b1)+2/y*(γ1-c):=by
 constructor <;>intro H
 · field_simp [hy.ne']
   linear_combination H
 · field_simp [hy.ne'] at H
   linear_combination H

#print axioms actual_velocity_variation
#print axioms actual_ampere
#print axioms actual_sourced_bianchi
end AdS5CFT4.Protected.GiantTwoForm
