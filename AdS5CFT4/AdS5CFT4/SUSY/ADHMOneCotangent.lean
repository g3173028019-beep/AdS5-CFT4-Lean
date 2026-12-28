import AdS5CFT4.SUSY.ADHMOneCharts
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! Actual overlap transition of the k=1 stable complex
quotient charts. The map I→I/I_l, J→I_l J is differentiable
on I_l≠0. Its true cotangent one-form ∑J_i dI_i is
invariant by the complex moment constraint (and horizontal
on the gauge direction). This is the original projective
cotangent chart law of T*CP^{N−1}, with separate centre ℂ².
Do not infer the full hyperkähler metric or all-k ADHM atlas.
-/
noncomputable section
namespace AdS5CFT4.SUSY.ADHMOne
variable {N:ℕ}
def theta(J dI:Fin N→ℂ):ℂ:=pairing J dI
theorem theta_horizontal(d:Data N)(c:cLevel d)(a:ℂ):
 theta d.J (fun i=>a*d.I i)=0:=by
 unfold theta pairing
 have C:pairing d.I d.J=0:=c
 have H:∑i:Fin N,d.J i*(a*d.I i)=a*pairing d.I d.J:=by
  rw [pairing,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring
 rw [H,C,mul_zero]
theorem theta_scaled(I J D:Fin N→ℂ)(g dg:ℂ)(hg:g≠0):
 theta (fun i=>g⁻¹*J i) (fun i=>dg*I i+g*D i)=
 theta J D+(dg/g)*pairing I J:=by
 unfold theta pairing
 rw [Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro i _
 field_simp [hg] <;>ring
theorem actual_scaled_derivative(I:ℂ→Fin N→ℂ)(g:ℂ→ℂ)(t dg:ℂ)(D:Fin N→ℂ)
 (G:HasDerivAt g dg t)(P:∀i,HasDerivAt (fun s=>I s i) (D i) t)(j:Fin N):
 HasDerivAt (fun s=>g s*I s j) (dg*I t j+g t*D j) t:=G.mul (P j)
theorem theta_actual_gauge(I J:ℂ→Fin N→ℂ)(g:ℂ→ℂ)(t dg:ℂ)(D:Fin N→ℂ)
 (hg:g t≠0)(G:HasDerivAt g dg t)(P:∀i,HasDerivAt (fun s=>I s i) (D i) t)
 (C:pairing (I t) (J t)=0):
 theta (fun i=>(g t)⁻¹*J t i) (fun i=>deriv (fun s=>g s*I s i) t)=theta (J t) D:=by
 have E:(fun i=>deriv (fun s=>g s*I s i) t)=(fun i=>dg*I t i+g t*D i):=
  funext fun i=>(actual_scaled_derivative I g t dg D G P i).deriv
 rw [E,theta_scaled _ _ _ _ _ hg,C,mul_zero,add_zero]
theorem transition_data(k:Fin N)(d:Data N)(hk:d.I k≠0):
 (normalized k d).I=(fun j=>d.I j/d.I k)∧
 (normalized k d).J=(fun j=>d.I k*d.J j):=by
 constructor <;>funext j <;>simp [normalized,scale,div_eq_mul_inv,mul_comm]
theorem actual_overlap_cocycle(k l:Fin N)(d:Data N)(h:d.I l≠0)(hk:d.I k≠0):
 normalized l (normalized k d)=normalized l d:=normalize_orbit l d h _ (inv_ne_zero hk)
theorem actual_cotangent_transition(I J:ℂ→Fin N→ℂ)(l:Fin N)(t:ℂ)(D:Fin N→ℂ)
 (P:∀i,HasDerivAt (fun s=>I s i) (D i) t)(h:I t l≠0)(C:pairing (I t) (J t)=0):
 theta (fun i=>I t l*J t i) (fun i=>deriv (fun s=>I s i/I s l) t)=theta (J t) D:=by
 have G:HasDerivAt (fun s=>(I s l)⁻¹) (-(D l)/(I t l)^2) t:=(P l).inv h
 have H:=theta_actual_gauge I J (fun s=>(I s l)⁻¹) t _ D (inv_ne_zero h) G P C
 simpa only [inv_inv,div_eq_mul_inv,mul_comm] using H
def Slot(k:Fin N):Submodule ℂ (Fin N→ℂ):=LinearMap.ker (LinearMap.proj k : (Fin N→ℂ)→ₗ[ℂ]ℂ)
theorem actual_chart_slot_dim(k:Fin N):Module.finrank ℂ (Slot k)+1=N:=by
 have S:Function.Surjective (LinearMap.proj k : (Fin N→ℂ)→ₗ[ℂ]ℂ):=by
  intro z
  refine ⟨Pi.single k z,?_⟩
  simp
 have H:=(LinearMap.proj k : (Fin N→ℂ)→ₗ[ℂ]ℂ).finrank_range_add_finrank_ker
 rw [LinearMap.range_eq_top.mpr S,finrank_top,Module.finrank_self] at H
 have E:Module.finrank ℂ (Fin N→ℂ)=N:=by simp
 rw [E] at H
 change Module.finrank ℂ ((LinearMap.proj k : (Fin N→ℂ)→ₗ[ℂ]ℂ).ker)+1=N
 omega
theorem actual_relative_chart_dim(k:Fin N):
 Module.finrank ℂ ((Slot k)×(Slot k))=2*(N-1):=by
 rw [Module.finrank_prod]
 have E:=actual_chart_slot_dim k
 omega
#print axioms theta_horizontal
#print axioms theta_actual_gauge
#print axioms actual_cotangent_transition
#print axioms actual_relative_chart_dim
end AdS5CFT4.SUSY.ADHMOne
