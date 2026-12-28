import AdS5CFT4.SUSY.FullMixedProductInteraction
import AdS5CFT4.SUSY.FullMixedRadialEvolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! True leading-log radial transfer from a single/multitrace
bra to the actual product of daughter trace operators. In
a selected closed finite homogeneous marked-letter sector
at weak coupling, t is the leading-log scaling time after
subtracting the common classical dimension. RG correspondence
is the same physical input as FullMixedRadialEvolution;
this is not an arbitrary finite-coupling OPE calculation. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixedRadial
open FullMixed Finset
open scoped BigOperators Classical
variable {K L N:ℕ}{I:Type*}[Fintype I][DecidableEq I]

def transfer(F:I→Mix K L N)(E:I→ℝ)(bra ket:Mix K L N)(t:ℝ):ℂ:=
  gram bra (evolution F E t ket)

theorem actual_transfer(F:I→Mix K L N)(E:I→ℝ)(bra ket:Mix K L N)(t:ℝ):
    transfer F E bra ket t=∑i,(Real.exp (-t*E i):ℂ)*gram (F i) ket*gram bra (F i):=by
  unfold transfer evolution
  change gramRight bra _=_
  rw [map_sum]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem actual_transfer_derivative(h:LPair K L→LPair K L→ℂ)
    (F:I→Mix K L N)(E:I→ℝ)(D:∀i,H h (F i)=(E i:ℂ) • F i)
    (bra ket:Mix K L N)(t:ℝ):
    HasDerivAt (transfer F E bra ket) (-gram bra (H h (evolution F E t ket))) t:=by
  have T:∀i:I,HasDerivAt (fun s:ℝ=>(Real.exp (-s*E i):ℂ)*gram (F i) ket*gram bra (F i))
      ((-((E i:ℂ))*(Real.exp (-t*E i):ℂ))*gram (F i) ket*gram bra (F i)) t:=by
    intro i
    have A:HasDerivAt (fun s:ℝ=>Real.exp (-s*E i)) (Real.exp (-t*E i)*(-E i)) t:=by
      simpa only [Pi.neg_apply,id_eq,neg_one_mul] using ((hasDerivAt_id t).neg.mul_const (E i)).exp
    have B:=A.ofReal_comp
    have C:= (B.mul_const (gram (F i) ket)).mul_const (gram bra (F i))
    convert C using 1
    push_cast
    ring
  have Q:=HasDerivAt.sum (u:=univ) (fun i _=>T i)
  convert Q using 1
  · funext s
    rw [actual_transfer,Finset.sum_apply]
  · rw [actual_generator h F E D]
    change -(gramRight bra _)=_
    rw [map_sum]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    change -((Real.exp (-t*E i):ℂ)*gram (F i) ket*(E i:ℂ)*gram bra (F i))=_
    ring

theorem actual_transfer_initial(h:LPair K L→LPair K L→ℂ)
    (F:I→Mix K L N)(E:I→ℝ)(D:∀i,H h (F i)=(E i:ℂ) • F i)
    (bra ket:Mix K L N)(V:ket=∑i,gram (F i) ket • F i):
    HasDerivAt (transfer F E bra ket) (-gram bra (H h ket)) 0:=by
  have A:=actual_transfer_derivative h F E D bra ket 0
  rwa [actual_zero F E ket V] at A

/-- In the chosen physical normalized leading-log sector,
the actual off-diagonal extremal transfer has an initial
logarithmic derivative sewn from all true H₂ contractions:
two internal pieces plus the explicit cross-trace two hits. -/
theorem actual_extremal_logSlope {m n:ℕ}(h:LPair K L→LPair K L→ℂ)(he:evenDensity h)
    (F:I→Mix K L N)(E:I→ℝ)(D:∀i,H h (F i)=(E i:ℂ) • F i)
    (bra:Mix K L N)(b:Fin m→Label K L)(t:TracePerm m)(c:Fin n→Label K L)(r:TracePerm n)
    (V:suTraceCreation b t (suTraceState c r)=
      ∑i,gram (F i) (suTraceCreation b t (suTraceState c r)) • F i):
    HasDerivAt (transfer F E bra (suTraceCreation b t (suTraceState c r)))
      (-gram bra ((∑v:Colors N m,HleftCreator h (List.ofFn (colorWord b t v)) (suTraceState c r))+
        suTraceCreation b t (H h (suTraceState c r))+
        (∑v:Colors N m,HcrossRead h (List.ofFn (colorWord b t v)) (suTraceState c r)))) 0:=by
  have A:=actual_transfer_initial h F E D bra _ V
  rwa [actual_trace_product_interaction h he] at A

#print axioms actual_transfer_derivative
#print axioms actual_extremal_logSlope
end AdS5CFT4.SUSY.FullMixedRadial
