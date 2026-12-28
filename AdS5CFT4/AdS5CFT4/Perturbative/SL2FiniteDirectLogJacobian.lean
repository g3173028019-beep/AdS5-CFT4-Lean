import AdS5CFT4.Perturbative.SL2FiniteDirectAbstractRow
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Actual general weak-origin strict derivative of the *full finite-g*
SL(2) counting map on the selected real physical sheet. Dressed
radical, external Z phase and infinite BES terms have independently
checked weak jets. No assumed inverse or finite-volume completeness. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Finite
open Real Filter Finset
open scoped Topology

abbrev RootVector(n:ℕ):=Fin n→ℝ
def rootCoordinate {n:ℕ}(i:Fin n):(ℝ×RootVector n)→L[ℝ]ℝ:=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin n=>ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ (RootVector n))

def weakRow {n:ℕ}(L:ℕ)(r:RootVector n)(i:Fin n):(ℝ×RootVector n)→L[ℝ]ℝ:=
    (L:ℝ) • ((1/(1+(2*r i)^2)) • ((2:ℝ) • rootCoordinate i))+
       ∑j, (1/(1+(r i-r j)^2)) • (rootCoordinate i-rootCoordinate j)
def fullWeakJac {n:ℕ}(L:ℕ)(r:RootVector n):(ℝ×RootVector n)→L[ℝ](RootVector n):=
  ContinuousLinearMap.pi (weakRow L r)

theorem physicalLog_row_jet {n L:ℕ}(r:RootVector n)(i:Fin n):
    HasStrictFDerivAt (fun z=>logMap L z i) (weakRow L r i) (0,r):=by
  let G:ℝ×RootVector n→ℝ:=fun z=>z.1
  let T:Fin n→(ℝ×RootVector n)→ℝ:=fun j z=>z.2 j
  have J:HasStrictFDerivAt G (ContinuousLinearMap.fst ℝ ℝ (RootVector n)) (0,r):=
    (ContinuousLinearMap.fst ℝ ℝ (RootVector n)).hasStrictFDerivAt
  have C:∀j,HasStrictFDerivAt (T j) (rootCoordinate j) (0,r):=
    fun j=>(rootCoordinate j).hasStrictFDerivAt
  have D:=countingRow_jet J (show G (0,r)=0 by rfl) C (L:ℝ) i
  exact D

theorem physicalLog_direct_jet {n L:ℕ}(r:RootVector n):
    HasStrictFDerivAt (logMap L) (fullWeakJac L r) (0,r):=by
  unfold fullWeakJac
  exact hasStrictFDerivAt_pi.mpr (fun i=>physicalLog_row_jet (L:=L) r i)

def physicalRootJac {n:ℕ}(L:ℕ)(r:RootVector n):RootVector n→L[ℝ]RootVector n:=
  (fullWeakJac L r).comp (ContinuousLinearMap.inr ℝ ℝ (RootVector n))

theorem actual_oneLoopJac {n L:ℕ}(r:RootVector n):
    HasFDerivAt (fun s i=>General.phase L s (s i)) (physicalRootJac L r) r:=by
  let J:=ContinuousLinearMap.inr ℝ ℝ (RootVector n)
  have D:HasFDerivAt (logMap L ∘ J) ((fullWeakJac L r).comp J) r:=
    (physicalLog_direct_jet (L:=L) r).hasFDerivAt.comp r J.hasFDerivAt
  have F:(fun s i=>General.phase L s (s i))=logMap L ∘ J:=by
    funext s
    exact (logMap_zero (L:=L) s).symm
  rw [F]
  exact D

#print axioms physicalLog_direct_jet
#print axioms actual_oneLoopJac
end AdS5CFT4.Perturbative.SL2.Finite
