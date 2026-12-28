import AdS5CFT4.Localization.WallAllSourceContinuity
import AdS5CFT4.Localization.WallMassHessian
import AdS5CFT4.Localization.WallMassQuadratic
/-! Joint global continuity of the actual full finite-rank wall at all
finite real sources, with exact electric/magnetic mass Hessians at zero.
The final Cartan assertion specializes to traceless SU(N) sources. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.WallAllSource
open WallHyper WallQuiver WallMassHessian
theorem continuous_Z (n:ℕ):Continuous (fun p:E n×E n↦Z n p.1 p.2):=by
  apply continuous_iff_seqContinuous.mpr
  intro w p T
  have M:∀ i:Fin n,Tendsto (fun k↦(w k).1 i) atTop (𝓝 (p.1 i)):=fun i↦(continuous_apply i).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp T)
  have E:∀ i:Fin n,Tendsto (fun k↦(w k).2 i) atTop (𝓝 (p.2 i)):=fun i↦(continuous_apply i).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp T)
  have C (i:Fin n):∃c:ℝ,∀k:ℕ,|(w k).1 i|≤c:=by
    obtain ⟨c,hc⟩:=(M i).abs.bddAbove_range
    exact ⟨c,fun k↦hc ⟨k,rfl⟩⟩
  choose c hc using C
  have N (i:Fin n):0≤c i:=(abs_nonneg _).trans (hc i 0)
  have B (k:ℕ) (i:Fin n):|(w k).1 i|≤∑j,c j:=(hc i k).trans (single_le_sum (f:=c) (fun j _↦N j) (mem_univ i))
  exact two_source (fun k↦(w k).1) (fun k↦(w k).2) p.1 p.2 (∑j,c j) B M E
theorem bound_both {n:ℕ}(m e:E n):‖Z n m e‖≤ min (zeroValue m) (zeroValue e):=by
  apply le_min (norm_Z m e)
  rw [mirror_all];exact norm_Z e m
def magneticFree {n:ℕ}(v:E n)(t:ℝ):ℝ:= -log ‖Z n 0 (fun i↦t*v i)‖
theorem magnetic_eq {n:ℕ}(v:E n):magneticFree v=free v:=by
  funext t;unfold magneticFree free;rw [mirror_all]
theorem both_hessian {n:ℕ}(v:E n)(T:∑i,v i=0):
    HasDerivAt (deriv (free v)) ((π^2*n/3)*∑i,v i^2) 0 ∧
    HasDerivAt (deriv (magneticFree v)) ((π^2*n/3)*∑i,v i^2) 0 := by
  have H:=hessian_ray v
  rw [tracefree_quadratic v T] at H
  have Q:HasDerivAt (deriv (free v)) ((π^2*n/3)*∑i,v i^2) 0:=by convert H using 1;ring
  exact ⟨Q,by rw [magnetic_eq];exact Q⟩
#print axioms continuous_Z
#print axioms both_hessian
end AdS5CFT4.Localization.WallAllSource
