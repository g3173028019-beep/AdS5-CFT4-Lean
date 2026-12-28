import AdS5CFT4.Protected.IIBInternalHodge
import AdS5CFT4.SUSY.ScalarIsometry
/-! Actual chiral SO(6) triple matrices from the SYM scalar six. The
ordered real internal axes are Re,Im of the same three complex coordinates
as the ambient round S⁵ chart. The triple matrix ρ_i ρ_j† ρ_k is symmetric
and has the chiral Hodge sign of the bulk light internal G3 sector. The
finite Gaussian integers evaluate exact constant entries before mapping to
complex matrices; no postulated representation matching is used. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino.ThreeForm
open AdS5CFT4.Protected.KK.InternalTwo AdS5CFT4.SUSY.Scalar
open Finset Matrix Complex
open scoped BigOperators Matrix ComplexConjugate
abbrev GMat:=Matrix (Fin 4) (Fin 4) GI
def gc(a:Axis)(j:Fin 3):GI:=grow j a
def gPack(a:Axis):GMat:=
 !![0,gc a 0,gc a 1,gc a 2;
 -gc a 0,0,star (gc a 2),-star (gc a 1);
 -gc a 1,-star (gc a 2),0,star (gc a 0);
 -gc a 2,star (gc a 1),-star (gc a 0),0]
def realAxis(a:Axis):Three:=fun j=>holRow j a
lemma gPack_read(a:Axis)(i j:Fin 4):GaussianInt.toComplex (gPack a i j)=pack (realAxis a) i j:=by
 fin_cases i <;>fin_cases j <;>simp [gPack,pack,realAxis,gc,map_grow,GaussianInt.toComplex_star,Complex.star_def]
def gTriple(I:Slot):GMat:=gPack (ix I 0)*(gPack (ix I 1))ᴴ*gPack (ix I 2)
def triple(I:Slot):FourByFour:=pack (realAxis (ix I 0))*(pack (realAxis (ix I 1)))ᴴ*pack (realAxis (ix I 2))
lemma gTriple_read(I:Slot)(i j:Fin 4):GaussianInt.toComplex (gTriple I i j)=triple I i j:=by
 unfold gTriple triple
 simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,map_sum,map_mul,gPack_read,GaussianInt.toComplex_star,Complex.star_def]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
lemma symmetric_GI:∀I:Slot,I.card=3→(gTriple I).transpose=gTriple I:=by decide +kernel
theorem triple_symmetric(I:Slot)(h:I.card=3):(triple I).transpose=triple I:=by
 ext i j
 have E:=congrArg GaussianInt.toComplex (congrFun (congrFun (symmetric_GI I h) i) j)
 simpa [Matrix.transpose_apply,gTriple_read] using E
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
lemma star_GI:∀I:Slot,I.card=3→∀i j:Fin 4,
 gint (swapSign Iᶜ I)*gTriple Iᶜ i j= -(gi*gTriple I i j):=by decide +kernel
theorem triple_chirality(I:Slot)(h:I.card=3)(i j:Fin 4):
 (swapSign Iᶜ I:ℂ)*triple Iᶜ i j= -(Complex.I*triple I i j):=by
 have E:=congrArg GaussianInt.toComplex (star_GI I h i j)
 simpa only [map_mul,map_neg,map_gint,map_gi,gTriple_read] using E
/-- Chiral three-form labels yield ten independent
complex symmetric matrices by taking one slot from each complementary
three-form pair. -/
def slots:Fin 10→Slot:=![{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,4,5}]
set_option maxRecDepth 6000 in
lemma slots_card:∀i:Fin 10,(slots i).card=3:=by decide +kernel
def gGram(a b:Fin 10):GI:=∑i:Fin 4,∑j:Fin 4,star (gTriple (slots a) i j)*gTriple (slots b) i j
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
lemma gram_GI:∀a b:Fin 10,gGram a b=(if a=b then 4 else 0):=by decide +kernel
theorem triple_gram(a b:Fin 10):
 (∑i:Fin 4,∑j:Fin 4,conj (triple (slots a) i j)*triple (slots b) i j)=(if a=b then 4 else 0):=by
 have E:=congrArg GaussianInt.toComplex (gram_GI a b)
 unfold gGram at E
 simp only [map_sum,map_mul,GaussianInt.toComplex_star,gTriple_read] at E
 by_cases H:a=b <;>simpa [H,map_ofNat] using E
end AdS5CFT4.Protected.Gaugino.ThreeForm
#print axioms AdS5CFT4.Protected.Gaugino.ThreeForm.triple_chirality
#print axioms AdS5CFT4.Protected.Gaugino.ThreeForm.triple_gram
