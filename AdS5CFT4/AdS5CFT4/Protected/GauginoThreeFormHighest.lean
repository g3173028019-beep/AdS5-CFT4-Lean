import AdS5CFT4.Protected.GauginoThreeFormClifford
/-! The exact selected k=1 angular source used in the original IIB
complex-three-form equations is ι_X(dz₁∧dz₂∧dz₃). Its constant ambient
Ω coefficients map, through the actual chiral triple matrices, onto one
symmetric highest-weight component. The Hermitian pairing on three-form
polarizations is explicit (source/response conjugation cannot be omitted).
This identifies the representation and selected polarization, not the
full interacting SCFT operator or absolute 10d coupling normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino.ThreeForm
open AdS5CFT4.Protected.KK.InternalTwo AdS5CFT4.SUSY.Scalar
open Finset Complex Matrix
open scoped Matrix BigOperators ComplexConjugate
def gHighest(i j:Fin 4):GI:=∑I:Slot,if I.card=3 then star (gAt I)*gTriple I i j else 0
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
lemma highest_GI:∀i j:Fin 4,gHighest i j=(if i=0 ∧ j=0 then -8 else 0):=by decide +kernel
def sourceMap(W:Slot→ℂ)(i j:Fin 4):ℂ:=
 -(1/8:ℂ)*∑I:Slot,if I.card=3 then conj (W I)*triple I i j else 0
lemma map_highest(i j:Fin 4):GaussianInt.toComplex (gHighest i j)=
 ∑I:Slot,if I.card=3 then conj (omegaAt I)*triple I i j else 0:=by
 unfold gHighest
 simp only [map_sum]
 apply sum_congr rfl;intro I _
 by_cases H:I.card=3 <;>simp [H,map_mul,GaussianInt.toComplex_star,map_gAt,gTriple_read]
theorem actual_selected_10(i j:Fin 4):sourceMap omegaAt i j=if i=0 ∧ j=0 then 1 else 0:=by
 unfold sourceMap
 rw [←map_highest,highest_GI]
 split_ifs <;>norm_num [map_ofNat]
/-- The original ambient radial primitive uses exactly these actual
holomorphic rows, not a different algebraic polarization. -/
theorem actual_ambient_source(i j:Fin 4):
 sourceMap (fun I=>holOmega (ix I 0) (ix I 1) (ix I 2)) i j=if i=0 ∧ j=0 then 1 else 0:=
 actual_selected_10 i j
end AdS5CFT4.Protected.Gaugino.ThreeForm
#print axioms AdS5CFT4.Protected.Gaugino.ThreeForm.actual_ambient_source
