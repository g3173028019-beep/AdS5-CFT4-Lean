import AdS5CFT4.Perturbative.DualParkeTaylor
import Mathlib.LinearAlgebra.Quotient.Basic
/-! # Dual superspace closure on the actual MHV Grassmann constraint.
The leg generators are those of the existing single exterior algebra.
Quotient the linear Grassmann-generator space by the eight genuine
supermomentum forms, so the cumulative θ polygon closes exactly. This
quotient is natural for the actual MHV numerator: every removed linear
form annihilates the real exterior degree-eight factor by its previously
proved Ward identity. It is not a scalar substitute for anticommuting
variables, nor a claim that δ⁸ itself survives as nonzero in the quotient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual
open Finset AdS5CFT4.SUSY
def qSpan {n:ℕ} (u:Fin n→Weyl):Submodule ℂ (Ward.LegVector n):=
    Submodule.span ℂ (Set.range (fun p:Fin 2×Fin 4=>Ward.qVector u p.1 p.2))
abbrev QLeg {n:ℕ} (u:Fin n→Weyl):=Ward.LegVector n ⧸ qSpan u
def eta {n:ℕ} (i:Fin n) (a:Fin 4):Ward.LegVector n:=Pi.single (i,a) 1
def qEta {n:ℕ} (u:Fin n→Weyl) (i:Fin n) (a:Fin 4):QLeg u:=
    (qSpan u).mkQ (eta i a)
theorem eta_wave_sum {n:ℕ} (u:Fin n→Weyl) (α:Fin 2) (a:Fin 4):
    (∑ i:Fin n,u i α•eta i a)=Ward.qVector u α a:=by
  classical
  ext j
  rcases j with ⟨j,b⟩
  simp only [eta,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.single_apply,Ward.qVector]
  by_cases H:b=a
  · subst b;simp [Prod.mk.injEq]
  · simp [H,Ne.symm H,Prod.mk.injEq]
theorem quotient_wave_zero {n:ℕ} (u:Fin n→Weyl) (α:Fin 2) (a:Fin 4):
    (∑ i:Fin n,u i α•qEta u i a)=0:=by
  unfold qEta
  simp_rw [←map_smul,←map_sum,eta_wave_sum,Submodule.mkQ_apply]
  exact (Submodule.Quotient.mk_eq_zero (qSpan u)).mpr (Submodule.subset_span ⟨(α,a),rfl⟩)
def deltaMul {n:ℕ} (u:Fin n→Weyl):Ward.LegVector n→ₗ[ℂ]Ward.SuperPoly n where
  toFun w:=ExteriorAlgebra.ι ℂ w*Ward.delta8 u
  map_add' x y:=by rw [map_add,add_mul]
  map_smul' r x:=by rw [map_smul,smul_mul_assoc];rfl
theorem removed_forms_ward {n:ℕ} (u:Fin n→Weyl):qSpan u≤LinearMap.ker (deltaMul u):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨α,a⟩,rfl⟩
  exact (LinearMap.mem_ker).mpr (Ward.chiral_ward u α a)
def quotientRead {n:ℕ} (u:Fin n→Weyl):QLeg u→ₗ[ℂ] Ward.SuperPoly n:=
    (qSpan u).liftQ (deltaMul u) (removed_forms_ward u)
theorem quotientRead_actual {n:ℕ} (u:Fin n→Weyl) (w:Ward.LegVector n):
    quotientRead u ((qSpan u).mkQ w)=ExteriorAlgebra.ι ℂ w*Ward.delta8 u:=rfl
def extendEta {n:ℕ} (N:0<n) (u:Fin n→Weyl) (i:ℕ) (a:Fin 4):QLeg u:=
    if H:i<n then qEta u ⟨i,H⟩ a else qEta u ⟨0,N⟩ a
theorem extendEta_read {n:ℕ} (N:0<n) (u:Fin n→Weyl) (i:Fin n) (a:Fin 4):
    extendEta N u i a=qEta u i a:=by simp [extendEta,i.isLt]
def theta {n:ℕ} (N:0<n) (u:Fin n→Weyl) (base:Fin 2→Fin 4→QLeg u)
    (i:ℕ) (α:Fin 2) (a:Fin 4):QLeg u:=
    base α a-∑ j∈range i,extend N u j α•extendEta N u j a
theorem theta_edge {n:ℕ} (N:0<n) (u:Fin n→Weyl) (base:Fin 2→Fin 4→QLeg u)
    (i:ℕ) (α:Fin 2) (a:Fin 4):
    theta N u base i α a-theta N u base (i+1) α a=
       extend N u i α•extendEta N u i a:=by
  unfold theta
  rw [sum_range_succ]
  abel
theorem theta_closed {n:ℕ} (N:0<n) (u:Fin n→Weyl) (base:Fin 2→Fin 4→QLeg u):
    theta N u base n=theta N u base 0:=by
  funext α a
  unfold theta
  rw [sum_range_zero,sub_zero,←Fin.sum_univ_eq_sum_range (fun j=>extend N u j α•extendEta N u j a) n]
  simp only [extend_read,extendEta_read,quotient_wave_zero,sub_zero]
end AdS5CFT4.Perturbative.Dual
#print axioms AdS5CFT4.Perturbative.Dual.quotientRead_actual
#print axioms AdS5CFT4.Perturbative.Dual.theta_closed
