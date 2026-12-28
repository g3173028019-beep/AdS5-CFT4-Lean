import AdS5CFT4.Perturbative.SL2FiniteDirectJacobianPositive
import AdS5CFT4.Perturbative.SL2GeneralFiniteMomentum

/-! Local genuine real finite-g continuation of every actual one-loop
noncompact root grid, with complete physical BES and exterior ratio.
This is the asymptotic Bethe equation only (no finite-L wrapping/full
QSC, global coupling continuation, complex-state completeness). -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Finite
open Real Filter Finset
open scoped Topology

theorem actual_local_branch {n L:ℕ}(HL:2≤L)(r:RootVector n):
    ∃ b:ℝ→RootVector n,b 0=r ∧ ContinuousAt b 0 ∧
      (∀ᶠ g in 𝓝 (0:ℝ),logMap L (g,b g)=logMap L (0,r)) ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),r),logMap L z=logMap L (0,r)↔b z.1=z.2:=by
  let D:=physicalLog_direct_jet (L:=L) r
  have I:((fullWeakJac L r).comp (ContinuousLinearMap.inr ℝ ℝ (RootVector n))).IsInvertible:=
    rootJac_invertible HL r
  let b:=D.implicitFunctionOfProdDomain I
  have A:=D.eventually_apply_eq_iff_implicitFunctionOfProdDomain I
  have B:b 0=r:=A.self_of_nhds.mp rfl
  have C:ContinuousAt b 0:=(D.hasStrictFDerivAt_implicitFunctionOfProdDomain I).continuousAt
  exact ⟨b,B,C,D.eventually_apply_implicitFunctionOfProdDomain I,A⟩

theorem ordered_nhds {n:ℕ}(r:RootVector n)(R:StrictMono r):
    ∀ᶠ s in 𝓝 r,StrictMono s:=by
  have H:∀i j:Fin n,i<j→∀ᶠ s in 𝓝 r,s i<s j:=by
    intro i j IJ
    exact (continuousAt_apply i r).eventually_lt (continuousAt_apply j r) (R IJ)
  have A:∀ᶠ s in 𝓝 r,∀i j:Fin n,i<j→s i<s j:=by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases IJ:i<j
    · exact (H i j IJ).mono (fun _ a _=>a)
    · exact Filter.Eventually.of_forall (fun _ a=>False.elim (IJ a))
  exact A.mono (fun _ S i j IJ=>S i j IJ)

theorem actual_grid_continuation {n L:ℕ}(HL:2≤L)(k:Fin n→Fin (L-1))(K:Monotone k):
    ∃ r:RootVector n, ∃ b:ℝ→RootVector n,StrictMono r ∧ b 0=r ∧ ContinuousAt b 0 ∧
    (∀i,General.phase L r (r i)=General.target (General.gridOffset k) i) ∧
    (∀ᶠ g in 𝓝 (0:ℝ),StrictMono (b g) ∧ (∀i,physicalBethe g L (b g) i) ∧
      ((∏i,MagnonRep.phase (momentum (b g i)))=1↔L∣General.gridCharge k)) ∧
    (∀ᶠ z in 𝓝 ((0:ℝ),r),
      (∀i,logMap L z i=General.target (General.gridOffset k) i) ↔ b z.1=z.2):=by
  obtain ⟨r,⟨R,H,_⟩,_⟩:=General.physical_grid_roots HL k K
  obtain ⟨b,B,C,D,E⟩:=actual_local_branch HL r
  have T:logMap L (0,r)=fun i=>General.target (General.gridOffset k) i:=by rw [logMap_zero];funext i;exact H i
  refine ⟨r,b,R,B,C,H,?_,?_⟩
  · have U:∀ᶠ g in 𝓝 (0:ℝ),StrictMono (b g):=
      (show Tendsto b (𝓝 0) (𝓝 r) by simpa [B] using C.tendsto).eventually (ordered_nhds r R)
    have W:∀ᶠ g:ℝ in 𝓝 0,|g|≤1/4:=
      ((continuous_abs.continuousAt (x:=(0:ℝ))).eventually_lt continuousAt_const (by norm_num)).mono fun _ Z=>Z.le
    filter_upwards [U,W,D] with g O G A
    have F(i:Fin n):logMap L (g,b g) i=General.target (General.gridOffset k) i:=by rw [A,T]
    exact ⟨O,actual_grid_finite G k _ F,actual_finite_cyclic_iff HL k g _ F⟩
  · filter_upwards [E] with z Z
    rw [←Z,T]
    exact ⟨fun H=>funext H,fun H i=>congrFun H i⟩

#print axioms actual_grid_continuation
end AdS5CFT4.Perturbative.SL2.Finite
