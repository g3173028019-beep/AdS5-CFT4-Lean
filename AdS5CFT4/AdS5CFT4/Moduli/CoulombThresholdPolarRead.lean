import AdS5CFT4.Moduli.CoulombThresholdPolarFock
import AdS5CFT4.Moduli.CoulombThresholdWeighted
/-! Actual selected polarized massive scalar-pair spectrum: original
matrix trace, five physical modes, Gaussian two-state coefficient,
measured phase space. A single isolated mass threshold recovers
its actual unoriented six-dimensional displacement axis. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open Real Filter Set Finset MultiPhoton StaticForce
open scoped Topology BigOperators
def rootD{N:ℕ}(x:Positions N)(r:RootPair N):RealSix:=displacement x r.val.1 r.val.2
def framesAdapted{N:ℕ}(x:Positions N)(B:RootPair N→FullScalarFrame):Prop:=
 ∀r,adapted (rootD x r) (B r)
theorem actual_frames_exist{N:ℕ}(x:Positions N)(sep:∀r:RootPair N,rootD x r≠0):
 ∃B:RootPair N→FullScalarFrame,framesAdapted x B:=by
 choose B hB using fun r=>actual_adapted_frame (sep r)
 exact ⟨B,hB⟩
def polarizedSpectrum{N:ℕ}(g:ℝ)(x:Positions N)(B:RootPair N→FullScalarFrame)
 (u:RealSix)(c s:ℝ):ℝ:=
 c+∑a:RootPair N,∑b:RootPair N,∑i:Fin 5,∑j:Fin 5,
  Complex.normSq (rootPolarAmplitude B u a b i j)*threshold (rootMass g x a) s
theorem actual_polarized_spectrum{N:ℕ}(g:ℝ)(x:Positions N)(sep:∀r:RootPair N,rootD x r≠0)
 (B:RootPair N→FullScalarFrame)(hB:framesAdapted x B)(u:RealSix)(c s:ℝ):
 polarizedSpectrum g x B u c s=weightedSpectrum (rootMass g x) (fun r=>transverseWeight (rootD x r) u) c s:=by
 unfold polarizedSpectrum weightedSpectrum
 congr 1
 apply sum_congr rfl
 intro a _
 rw [sum_eq_single a]
 · simp only [actual_polar_color,if_true,←sum_mul]
   rw [actual_flavor_inclusive (sep a) (hB a)]
 · intro b _ h
   simp [actual_polar_color,h.symm]
 · intro H;exact (H (mem_univ a)).elim
def polarCusp{N:ℕ}(g:ℝ)(x:Positions N)(B:RootPair N→FullScalarFrame)
 (u:RealSix)(c S h:ℝ):ℝ:=
 (polarizedSpectrum g x B u c (S+h)-polarizedSpectrum g x B u c S)/sqrt h
theorem physical_polarized_cusp{N:ℕ}(g:ℝ)(x:Positions N)(sep:∀r:RootPair N,rootD x r≠0)
 (B:RootPair N→FullScalarFrame)(hB:framesAdapted x B)(u:RealSix)(c:ℝ){S:ℝ}(HS:0<S):
 Tendsto (polarCusp g x B u c S) (𝓝[>]0)
 (𝓝 (weightedAt (rootMass g x) (fun r=>transverseWeight (rootD x r) u) S/(16*π^2*sqrt S))):=by
 unfold polarCusp
 simp_rw [actual_polarized_spectrum g x sep B hB]
 exact actual_weighted_cusp _ _ c HS
theorem actual_isolated_root_line{N M:ℕ}(g h:ℝ)(x:Positions N)(y:Positions M)
 (sx:∀r:RootPair N,rootD x r≠0)(sy:∀r:RootPair M,rootD y r≠0)
 (B:RootPair N→FullScalarFrame)(C:RootPair M→FullScalarFrame)
 (hB:framesAdapted x B)(hC:framesAdapted y C)
 (r:RootPair N)(q:RootPair M){S:ℝ}(HS:0<S)
 (R:4*(rootMass g x r)^2=S)(Q:4*(rootMass h y q)^2=S)
 (UX:∀p:RootPair N,4*(rootMass g x p)^2=S→p=r)
 (UY:∀p:RootPair M,4*(rootMass h y p)^2=S→p=q)
 (c d:RealSix→ℝ)
 (E:∀u:RealSix,∀s>0,polarizedSpectrum g x B u (c u) s=polarizedSpectrum h y C u (d u) s):
 ∃a:ℝ,a≠0 ∧ ∀I:Fin 6,rootD x r I=a*rootD y q I:=by
 apply recover_root_line (sx r) (sy q)
 intro u
 have P:∀s>0,weightedSpectrum (rootMass g x) (fun p=>transverseWeight (rootD x p) u) (c u) s=
   weightedSpectrum (rootMass h y) (fun p=>transverseWeight (rootD y p) u) (d u) s:=by
  intro s S0
  simpa only [actual_polarized_spectrum g x sx B hB,actual_polarized_spectrum h y sy C hC] using E u s S0
 have W:=unique_weighted_at _ _ _ _ (c u) (d u) P HS
 rw [isolated_root_weight _ _ r R UX,isolated_root_weight _ _ q Q UY] at W
 exact W
#print axioms actual_frames_exist
#print axioms actual_polarized_spectrum
#print axioms physical_polarized_cusp
#print axioms actual_isolated_root_line
end AdS5CFT4.Moduli.CoulombThreshold
