import AdS5CFT4.Moduli.D3IIBProduct
import AdS5CFT4.Moduli.D3RRBianchi

/-! Ten-dimensional classical IIB throat, in the sector with constant
axiodilaton, no 3-forms, and self-dual 5-form. The component Einstein
equation is the factorial-normalized F_MPQRS F_N{}^PQRS / 96.
Our metric uses the string-frame D3 radius; the canonical source in this
normalization is gs times the flux counted by the D3 charge quantum. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB
open Matrix BigOperators Set
open AdS5CFT4.Perturbative.Penrose
open RR

/-- Canonical magnetic orthonormal-frame coefficient, obtained from the
integral of the actual normal derivative, divided by the physical S⁵ volume. -/
def magneticDensity (gs L r:ℝ) :=
  gs*magneticFiveFlux gs 0 (L^4) r/(sphereMeasure.real univ*L^5)

theorem magnetic_density {gs L r:ℝ} (hg:0<gs) (hL:0<L) (hr:0<r) :
    magneticDensity gs L r=4/L := by
  rw [magneticDensity,integrated_five_flux gs 0 (L^4) hr,fiveSphere_area]
  field_simp [hg.ne',hL.ne',Real.pi_ne_zero]

/-- For fixed connection coefficients the genuine covariant scalar Hessian
has two partial derivatives and the connection correction, both vanishing
for constant dilaton and axion. This works for any contraction and chart. -/
def covScalarHess {n:ℕ} (f:V n→ℝ) (q u v gamma:V n) : ℝ :=
  fderiv ℝ (fun y↦fderiv ℝ f y v) q u-fderiv ℝ f q gamma
theorem frozen_scalar {n:ℕ} (c:ℝ) (q u v gamma:V n) :
    fderiv ℝ (fun _:V n↦c) q=0 ∧ covScalarHess (fun _↦c) q u v gamma=0 := by
  simp [covScalarHess]
theorem no_threeforms {p:PChart} :
    extDeriv (fun _:PChart↦(0:PChart [⋀^Fin 3]→L[ℝ] ℝ)) p=0 ∧
    extDeriv (fun _:PChart↦(0:PChart [⋀^Fin 7]→L[ℝ] ℝ)) p=0 := by
  constructor <;> ext v <;> simp [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- Every frame component of the 10d Einstein equation, the full
self-duality test, Bianchi (hence five-form EOM), charge-radius dictionary
and frozen scalar equations. No SYM duality, UV completion, or statement
about four macroscopic dimensions is used or concluded. -/
theorem physical_throat_IIB {gs L r:ℝ} (hg:0<gs) (hL:0<L) (hr:0<r)
    (α:ℝ) (N:ℕ) (q:PChart) (hz:0<q.1 4) (s:FiveSphere) :
    (∀i j:FI,tenRicci L (q.1 4) (fun m↦q.1 (Fin.castSucc m)) s i j=
      RRstress (magneticDensity gs L r) (join i) (join j)) ∧
    HodgePair (F5 (magneticDensity gs L r)) (F5 (magneticDensity gs L r)) ∧
    extDeriv (localF5 (magneticDensity gs L r) (adsDensity L) (stereographicDensity L)) q=0 ∧
    (magneticFiveFlux gs 0 (L^4) r = (2*Real.pi)^4*α^2*N ↔ L^4=4*Real.pi*gs*N*α^2) ∧
    (∀(c:ℝ) (x u v gamma:V 10),covScalarHess (fun _↦c) x u v gamma=0) := by
  rw [magnetic_density hg hL hr]
  exact ⟨tensor_Einstein hL hz _ s,star_selfdual _,chart_F5_closed _ _ hz,
    quantized_flux_iff_charge hg hr 0 (L^4) N,fun c x u v gamma↦(frozen_scalar c x u v gamma).2⟩

#print axioms physical_throat_IIB
#print axioms no_threeforms
end AdS5CFT4.Moduli.IIB
