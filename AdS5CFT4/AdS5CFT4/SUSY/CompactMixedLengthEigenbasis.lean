import AdS5CFT4.SUSY.CompactMixedFiniteRankEnergy
import AdS5CFT4.SUSY.CompactMixedFiniteRankDimension
import Mathlib.Analysis.InnerProductSpace.Spectrum
/-! Build the complete physical finite-length Hermitian spectral
basis directly from the original measured positive Fock Gram.
No independent trace coordinate or fitted spectral assumption. -/
noncomputable section
namespace AdS5CFT4.SUSY.CompactMixed
open scoped Classical
set_option backward.isDefEq.respectTransparency true

@[instance_reducible] def compactPhysicalCore(N l:ℕ):InnerProductSpace.Core ℂ (physicalCut N l) where
  inner u v:=gram (u:Mix N) (v:Mix N)
  conj_inner_symm u v:=gram_hermitian _ _
  re_inner_nonneg u:=gram_nonneg _
  add_left u v w:=by change gram ((u:Mix N)+(v:Mix N)) (w:Mix N)=_;exact gram_add_left _ _ _
  smul_left u v r:=by change gram (r • (u:Mix N)) (v:Mix N)=_;exact gram_smul_left _ _ _
  definite u h:=by
    by_contra E
    have G:0<(gram (u:Mix N) (u:Mix N)).re:=gram_positive _ (fun H=>E (Subtype.ext H))
    change gram (u:Mix N) (u:Mix N)=0 at h
    rw [h,Complex.zero_re] at G
    exact (lt_irrefl 0) G

abbrev physicalDim(N l:ℕ):ℕ:=Module.finrank ℂ (physicalCut N l)

structure LengthSpectrum(N l:ℕ) where
  basis:Module.Basis (Fin (physicalDim N l)) ℂ (physicalCut N l)
  energy:Fin (physicalDim N l)→ℝ
  eigen:∀i,physicalH N l (basis i)=(energy i:ℂ) • basis i
  measured:∀i j,gram (basis i:Mix N) (basis j:Mix N)=if i=j then 1 else 0

def actualLengthSpectrum(N l:ℕ):LengthSpectrum N l:=by
  let V:=physicalCut N l
  letI : FiniteDimensional ℂ V:=actual_physical_cut_finite N l
  letI : InnerProductSpace.Core ℂ V:=compactPhysicalCore N l
  letI : NormedAddCommGroup V:=InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℂ)
  letI : InnerProductSpace ℂ V:=InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  have H:(physicalH N l:Module.End ℂ V).IsSymmetric:=fun x y=>actual_flavor_Hadj N (x:Mix N) (y:Mix N)
  let B:=H.eigenvectorBasis rfl
  exact ⟨B.toBasis,H.eigenvalues rfl,H.apply_eigenvectorBasis rfl,orthonormal_iff_ite.mp B.orthonormal⟩

theorem actual_spectral_linear_bounds{N:ℕ}(hN:0<N)(l:ℕ)(i:Fin (physicalDim N l)):
    0≤(actualLengthSpectrum N l).energy i∧
      (actualLengthSpectrum N l).energy i≤4*(N:ℝ)^2*l:=by
  let s:=actualLengthSpectrum N l
  let v:Mix N:=s.basis i
  have hv:v≠0:=by intro E;exact s.basis.ne_zero i (Subtype.ext E)
  have hl:flavorLength N v=(l:ℂ) • v:=(physicalCut_mem.mp (s.basis i).property).1
  have hH:=congrArg (fun w:physicalCut N l=>(w:Mix N)) (s.eigen i)
  change H N v=(s.energy i:ℂ) • v at hH
  exact actual_fixed_rank_linear_spectrum hN v hv l (s.energy i) (by positivity) hl hH

#print axioms compactPhysicalCore
#print axioms actualLengthSpectrum
#print axioms actual_spectral_linear_bounds
end AdS5CFT4.SUSY.CompactMixed
