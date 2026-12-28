import AdS5CFT4.Moduli.D3BlackThermal
import Mathlib.Tactic

/-! # A real homogeneous shear of the Einstein black brane in ingoing EF gauge

Keep g_vr=1, g_vv=−F(r), g_ii=(r/L)² exp(εᵢ φ(v,r)), ε=(1,−1,0).
The transverse determinant is independent of φ. Compute the fibre Ricci
components from the five-index connection contraction, not an analogy
with the AdS₄ tensor equation. EF smoothness is the ingoing condition. -/
noncomputable section
namespace AdS5CFT4.Gauge.HotShear
open AdS5CFT4.Moduli.Black
open Ix
open scoped BigOperators

structure Jet where
  r : ℝ
  L : ℝ
  F : ℝ
  F' : ℝ
  φ : ℝ
  v1 : ℝ
  r1 : ℝ
  vr2 : ℝ
  rr2 : ℝ

def σ : Fin 3 → ℝ := ![1,-1,0]
def spaceG (P : Jet) (i : Fin 3) := (P.r/P.L)^2*Real.exp (σ i*P.φ)
def uv (P : Jet) (i : Fin 3) := σ i*P.v1/2
def ur (P : Jet) (i : Fin 3) := 1/P.r+σ i*P.r1/2
def uvr (P : Jet) (i : Fin 3) := σ i*P.vr2/2
def urr (P : Jet) (i : Fin 3) := -1/P.r^2+σ i*P.rr2/2

/-- The unchanged EF block and the actual warped metric and inverse. -/
def met (P : Jet) : Ix → Ix → ℝ
  | x i,x j => if i=j then spaceG P i else 0
  | a,b => AdS5CFT4.Moduli.Black.metric P.L P.r P.F a b
def inv (P : Jet) : Ix → Ix → ℝ
  | x i,x j => if i=j then (spaceG P i)⁻¹ else 0
  | a,b => AdS5CFT4.Moduli.Black.inverse P.L P.r P.F a b
def dmetric (P : Jet) : Ix → Ix → Ix → ℝ
  | v,x i,x j => if i=j then 2*spaceG P i*uv P i else 0
  | r,x i,x j => if i=j then 2*spaceG P i*ur P i else 0
  | r,v,v => -P.F'
  | _,_,_ => 0

def connection (P : Jet) (i j k : Ix) :=
  sum5 fun a => inv P i a/2*(dmetric P j a k+dmetric P k a j-dmetric P a j k)

/-- Block-Christoffel expansion to be checked below against all components. -/
def symb (P : Jet) : Ix → Ix → Ix → ℝ
  | v,v,v => P.F'/2
  | r,v,v => P.F*P.F'/2
  | r,r,v | r,v,r => -P.F'/2
  | v,x i,x j => if i=j then -spaceG P i*ur P i else 0
  | r,x i,x j => if i=j then -spaceG P i*(uv P i+P.F*ur P i) else 0
  | x i,v,x j | x i,x j,v => if i=j then uv P i else 0
  | x i,r,x j | x i,x j,r => if i=j then ur P i else 0
  | _,_,_ => 0

set_option maxHeartbeats 900000 in
theorem connection_expansion (P : Jet) (hL : 0<P.L) (hr : 0<P.r) (i j k : Ix) :
    connection P i j k=symb P i j k := by
  have ng (l : Fin 3) : spaceG P l≠0 := by unfold spaceG; positivity
  cases i <;> cases j <;> cases k <;>
    simp [connection,sum5,inv,inverse,dmetric,symb,Fin.sum_univ_three,ite_mul,mul_ite]
  all_goals (try split_ifs) <;> subst_vars <;> simp_all [ng] <;> field_simp [ng] <;> ring

/-- The derivative ∂ᵥΓᵛᵢᵢ+∂ᵣΓʳᵢᵢ; the coordinate-fibre derivative
of all Γ traces vanishes by homogeneity. -/
def dGammaFibre (P : Jet) (i : Fin 3) :=
  -spaceG P i*(2*uv P i*ur P i+uvr P i) -
    spaceG P i*(2*ur P i*(uv P i+P.F*ur P i)+uvr P i+P.F'*ur P i+P.F*urr P i)

def fibreRic (P : Jet) (i : Fin 3) :=
  (dGammaFibre P i + sum5 fun a => sum5 fun b =>
    connection P a (x i) (x i)*connection P b a b -
    connection P b (x i) a*connection P a (x i) b)/(spaceG P i)

/-- The dimension-three area expansion 3/r is computed by summing the
three transverse directions. Ingoing coordinate derivatives yield 2φ_vr. -/
theorem fibre_ricci (P : Jet) (hL : 0<P.L) (hr : 0<P.r) (i : Fin 3) :
    fibreRic P i =
      -(2*uvr P i+P.F'*ur P i+P.F*urr P i+3/P.r*(uv P i+P.F*ur P i)) := by
  unfold fibreRic
  simp only [connection_expansion P hL hr]
  fin_cases i <;> norm_num [dGammaFibre,symb,sum5,Fin.sum_univ_three,σ,ur,uv,uvr,urr]
    <;> field_simp [hr.ne',show ∀ i, spaceG P i≠0 by intro i; unfold spaceG; positivity] <;> ring

def wave (P : Jet) := 2*P.vr2+P.F*P.rr2+(P.F'+3/P.r*P.F)*P.r1+3/P.r*P.v1

theorem fibre_anisotropy (P : Jet) (hL : 0<P.L) (hr : 0<P.r) :
    fibreRic P 0-fibreRic P 1 = -wave P := by
  rw [fibre_ricci P hL hr,fibre_ricci P hL hr]
  norm_num [wave,ur,uv,uvr,urr,σ]; ring

#print axioms connection_expansion
#print axioms fibre_anisotropy
end AdS5CFT4.Gauge.HotShear
