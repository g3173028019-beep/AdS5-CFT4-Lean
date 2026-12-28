import AdS5CFT4.Protected.JanusDilatonRicci
import AdS5CFT4.Protected.JanusDilatonTurning

/-! Actual pure dilaton Einstein equations in the supplied consistent
two-derivative IIB truncation with constant sphere, axion and zero
G3. Fixed round self-dual five-form gives the cosmological term
R_{AB}=−4 g_{AB}+½∂_Aφ∂_Bφ (L=1). The ten-dimensional uplift and
full stability are not assumed to follow from merely solving
a scalar first-integral equation. -/
noncomputable section
namespace AdS5CFT4.Protected.DilatonJanus
open AdS5CFT4.Moduli.RGWall Real Filter
open Ix
open scoped BigOperators Topology
def eRow(A z d dd p:ℝ)(a c:I):ℝ:=
  ricciValue A z d dd a c+4*metric A z a c-(if a=r∧c=r then p^2/2 else 0)
theorem independent_rows (A z d dd p:ℝ)(hz:0<z):
    (∀a c:I,eRow A z d dd p a c=0)↔
      d^2=1-exp (-2*A)+p^2/24∧dd=exp (-2*A)-p^2/6:=by
  have E:exp (-(2*A))*exp (2*A)=1:=by rw [←exp_add,neg_add_cancel,exp_zero]
  constructor
  · intro h
    have R:=h r r
    have S:=h (b 1) (b 1)
    simp [eRow,ricciValue,metric] at R
    simp [eRow,ricciValue,metric,eta] at S
    field_simp [hz.ne'] at S
    have T:dd+4*d^2=4-3*exp (-2*A):=by
      have U:exp (-(2*A))*exp (2*A)=1:=E
      have V:=congrArg (fun x:ℝ=>x*exp (-2*A)) S
      linear_combination (norm:=ring_nf) -V+(-dd-4*d^2+4)*U
    constructor <;>linarith
  · rintro ⟨f,g⟩ a c
    cases a <;>cases c <;>simp [eRow,ricciValue,metric]
    · linarith
    · rename_i i j
      split_ifs with H
      · subst j
        field_simp [hz.ne']
        have T:dd+4*d^2=4-3*exp (-2*A):=by linarith
        -- The exponential product is the actual inverse warp factor.
        linear_combination (norm:=ring_nf) -eta i*exp (2*A)*T+
          3*eta i*E
      · simp [H]
theorem true_Einstein {A D:ℝ→ℝ}{u dd z p:ℝ}
   (h:∀ᶠ t in 𝓝 u,HasDerivAt A (D t) t)(hu:HasDerivAt A (D u) u)
   (hD:HasDerivAt D dd u)(hz:0<z):
   (∀a c:I,ricci A u z a c+4*metric (A u) z a c=
       (if a=r∧c=r then p^2/2 else 0))↔
   (D u)^2=1-exp (-2*A u)+p^2/24∧dd=exp (-2*A u)-p^2/6:=by
  rw [←independent_rows (A u) z (D u) dd p hz]
  simp only [original_warp_ricci h hu hD hz,eRow,sub_eq_zero]
def scalarLap(A φ:ℝ→ℝ)(u z:ℝ):ℝ:=sum5 (fun i=>sum5 (fun j=>
  inverse (A u) z i j*
   (coord i (fun x s=>coord j (fun y _=>φ y) x s) u z-
     sum5 (fun k=>christoffel A u z k i j*coord k (fun x _=>φ x) u z))))
theorem actual_scalar_lap {A φ:ℝ→ℝ}{u d z:ℝ}
   (h:HasDerivAt A d u)(hz:0<z):
    scalarLap A φ u z=deriv (deriv φ) u+4*d*deriv φ u:=by
  unfold scalarLap
  simp only [actual_symbols h hz]
  simp [sum5,coord,inverse,symbol,sliceNum,Fin.sum_univ_four,q,eta,dlt]
  field_simp [hz.ne',(exp_pos (2*A u)).ne']
  ring
/-- If φ'=c exp(−4A), the original Einstein constraint agrees with
the factored turning polynomial; this is not an independent
phenomenological potential. -/
theorem true_first_integral (A d c:ℝ):
    d^2=1-exp (-2*A)+(c*exp (-4*A))^2/24↔
      d^2=firstIntegral (c^2/24) (exp (-2*A)):=by
  unfold firstIntegral
  have E:exp (-4*A)=(exp (-2*A))^2:=by
    rw [pow_two,←exp_add];congr 1;ring
  rw [E];ring_nf
#print axioms true_Einstein
#print axioms actual_scalar_lap
#print axioms true_first_integral
end AdS5CFT4.Protected.DilatonJanus
