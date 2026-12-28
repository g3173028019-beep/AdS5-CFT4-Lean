import AdS5CFT4.SUSY.SpinningMarginalPhysicalSource
import AdS5CFT4.SUSY.FiniteSchurLocalMarginal
/-! The tensor angular source now closes the real normalized physical
Feynman--Hellmann path for any selected finite packet of spinning
primaries. A simple isolated seed is enough for local state existence,
not a postulate of a differentiable eigenbasis. The measured primary
matrix elements and fixed-frame/contact prescription remain inputs. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open Matrix BigOperators Filter Set Real FiniteSchur
open scoped Topology
variable {A:Type*}[Fintype A][DecidableEq A]

theorem actual_spinning_FH_path(H:ℝ→HMat A)(spin:Option A→ℕ)
    (coeff:ℝ→Option A→Option A→ℕ→ℂ)(hH:∀t,(H t).IsHermitian)(t₀ g:ℝ)(hg:0<g)
    (G:∀i,2*g≤|seedEnergy (H t₀)-compE (H t₀) (hH t₀) i|)
    (Z:∀i,H t₀ (some i) none=0)
    (dH:∀t i j,HasDerivAt (fun s=>H s i j)
      (measuredMatrixEntry (spin i) (spin j) (coeff t i j)) t):
    ∃δ:ℝ,0<δ∧∃E:ℝ→ℝ,∃v:ℝ→Option A→ℂ,Continuous E∧Continuous v∧
      E t₀=seedEnergy (H t₀)∧v t₀=pureSeed∧∀t∈Ioo (t₀-δ) (t₀+δ),
      normVecSq (v t)=1∧H t *ᵥ v t=(E t:ℂ) • v t∧
      49/53≤Complex.normSq (v t none)∧
      HasDerivAt E (-(2*π^2)*(mixedRead (v t) (packetSource spin (coeff t)) (v t)).re) t∧
      ∀i,DifferentiableAt ℝ (fun u=>v u i) t:=by
  let C:=fun t=>packetSource spin (coeff t)
  have dC:∀t i j,HasDerivAt (fun s=>H s i j) (marginalMatrix (C t) i j) t:=by
    intro t i j
    have R:=congrFun (congrFun (actual_packet_source spin (coeff t)) i) j
    change measuredMatrixEntry (spin i) (spin j) (coeff t i j)=marginalMatrix (C t) i j at R
    rw [←R]
    exact dH t i j
  obtain ⟨δ,hδ,E,v,cE,cv,E₀,V₀,M⟩:=actual_local_marginal_path H C hH t₀ g hg G Z dC
  refine ⟨δ,hδ,E,v,cE,cv,E₀,V₀,?_⟩
  intro t ht
  obtain ⟨_,n,e,w,_,_,d,cv'⟩:=M t ht
  exact ⟨n,e,w,d,cv'⟩

#print axioms actual_spinning_FH_path
end AdS5CFT4.SUSY.SpinningMarginal
