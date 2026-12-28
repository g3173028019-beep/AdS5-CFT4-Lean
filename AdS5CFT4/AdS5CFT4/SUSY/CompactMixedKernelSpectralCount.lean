import AdS5CFT4.SUSY.CompactMixedLengthEigenbasis
/-! The zero-energy spectral multiplicity of the actual physical
length H is exactly its true finite-dimensional harmonic kernel.
No trace-count assumption or unverified degeneracy split. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency true

def zeroEnergySet{N l:ℕ}(s:LengthSpectrum N l):Set (Fin (physicalDim N l)):={i|s.energy i=0}

lemma spectral_repr_H{N l:ℕ}(s:LengthSpectrum N l)(v:physicalCut N l)(i:Fin (physicalDim N l)):
    s.basis.repr (physicalH N l v) i=(s.energy i:ℂ)*s.basis.repr v i:=by
  have E:physicalH N l v=∑j,s.basis.repr v j • ((s.energy j:ℂ) • s.basis j):=by
    conv_lhs=>rw [←s.basis.sum_repr v]
    simp only [map_sum,map_smul,s.eigen]
  rw [E]
  change (Finsupp.lapply i : (Fin (physicalDim N l)→₀ℂ)→ₗ[ℂ]ℂ) (s.basis.repr _) = _
  simp only [map_sum,map_smul,Finsupp.lapply_apply,Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ h;simp [Ne.symm h]
  · simp

theorem actual_kernel_coords{N l:ℕ}(s:LengthSpectrum N l)(v:physicalCut N l):
    v∈LinearMap.ker (physicalH N l)↔
      s.basis.repr v∈Finsupp.supported ℂ ℂ (zeroEnergySet s):=by
  change physicalH N l v=0↔(↑(s.basis.repr v).support:Set _)⊆zeroEnergySet s
  constructor
  · intro h i hi
    have E:=spectral_repr_H s v i
    rw [h,map_zero,Finsupp.zero_apply] at E
    have R:s.basis.repr v i≠0:=Finsupp.mem_support_iff.mp hi
    exact_mod_cast ((mul_eq_zero.mp E.symm).resolve_right R)
  · intro h
    apply s.basis.repr.injective
    ext i
    rw [map_zero,Finsupp.zero_apply,spectral_repr_H]
    by_cases E:s.basis.repr v i=0
    · rw [E,mul_zero]
    · have H:s.energy i=0:=h (Finsupp.mem_support_iff.mpr E)
      rw [H,Complex.ofReal_zero,zero_mul]

def kernelCoordinates{N l:ℕ}(s:LengthSpectrum N l):
    LinearMap.ker (physicalH N l)≃ₗ[ℂ]Finsupp.supported ℂ ℂ (zeroEnergySet s):=
  LinearEquiv.ofBijective
    (((s.basis.repr.toLinearMap).comp (LinearMap.ker (physicalH N l)).subtype).codRestrict
      (Finsupp.supported ℂ ℂ (zeroEnergySet s)) (fun v=>(actual_kernel_coords s _).mp v.property))
    (by
      constructor
      · intro u v E
        apply Subtype.ext
        apply s.basis.repr.injective
        exact congrArg Subtype.val E
      · intro c
        let v:=s.basis.repr.symm (c:Fin (physicalDim N l)→₀ℂ)
        have h:v∈LinearMap.ker (physicalH N l):=by
          apply (actual_kernel_coords s v).mpr
          rw [show s.basis.repr v=(c:Fin (physicalDim N l)→₀ℂ) from s.basis.repr.apply_symm_apply _]
          exact c.property
        refine ⟨⟨v,h⟩,Subtype.ext ?_⟩
        exact s.basis.repr.apply_symm_apply _)

def protectedCount(N l:ℕ):ℕ:=(Finset.univ.filter fun i:Fin (physicalDim N l)=>(actualLengthSpectrum N l).energy i=0).card

theorem actual_protected_count(N l:ℕ):Module.finrank ℂ (LinearMap.ker (physicalH N l))=protectedCount N l:=by
  classical
  let s:=actualLengthSpectrum N l
  calc
    _=Module.finrank ℂ (Finsupp.supported ℂ ℂ (zeroEnergySet s)):=LinearEquiv.finrank_eq (kernelCoordinates s)
    _=Module.finrank ℂ ((zeroEnergySet s)→₀ℂ):=LinearEquiv.finrank_eq (Finsupp.supportedEquivFinsupp _)
    _=Fintype.card (zeroEnergySet s):=Module.finrank_finsupp_self ℂ
    _=protectedCount N l:=by
      unfold zeroEnergySet protectedCount
      dsimp [s]
      rw [Fintype.card_subtype]
      simp

#print axioms actual_kernel_coords
#print axioms kernelCoordinates
#print axioms actual_protected_count
end AdS5CFT4.SUSY.CompactMixed
