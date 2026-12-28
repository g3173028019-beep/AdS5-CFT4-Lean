import AdS5CFT4.SUSY.MWActionBilinear
/-! First-order classical action jet, actual finite-colour
ordered trace and Grassmann variation. With selected
constant odd parameter e ε, take Dψ as the actual covariant
fermion jet at the point. The variation of the curvature
is the antisymmetrized covariant gauge tangent, and the
variation of the gaugino jet uses the actual DF jet.
Separate the literal product-rule boundary pieces from
bulk cancellation. This leaf does not establish arbitrary
global boundary conditions or a complete quantum action. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWAction
open IIBSpin ClassicalSYM MWBianchi AdS5CFT4.Gauge MWCubic
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}

def actualCurvature{R:Type*}[CommRing R](p:Chart R)(C:Bosons N R)(ev:R→+*ℂ):
 I10→I10→Colour N ℂ:=fun i j=>(tensor p C (labelEquiv i) (labelEquiv j)).map ev
lemma actualCurvature_skew{R:Type*}[CommRing R](p:Chart R)(C:Bosons N R)(ev:R→+*ℂ)(i j:I10):
 actualCurvature p C ev j i= -actualCurvature p C ev i j:=by
 unfold actualCurvature
 rw [tensor_skew]
 ext a b;simp

def gaugeTangent(e:V)(ε:V32)(d:FermionJet N V)(i j:I10):Mat N V:=
 gaugeEvenVariation e ε (d i) j-gaugeEvenVariation e ε (d j) i
def bosonFirst(e:V)(ε:V32)(F:I10→I10→Colour N ℂ)(d:FermionJet N V):Grass ℂ V:=
 (1/2:ℂ) • ∑i:I10,∑j:I10,(sig10 i*sig10 j) • Matrix.trace (evenEmbed (F i j)*gaugeTangent e ε d i j)
def bosonTransport(e:V)(ε:V32)(F:I10→I10→Colour N ℂ)(d:FermionJet N V):Grass ℂ V:=
 ∑i:I10,∑j:I10,(sig10 i*sig10 j) • Matrix.trace (evenEmbed (F i j)*gaugeEvenVariation e ε (d i) j)

lemma evenEmbed_neg(F:Colour N ℂ):evenEmbed (V:=V) (-F)= -evenEmbed F:=by
 ext i j;simp [evenEmbed]
theorem actual_boson_first(e:V)(ε:V32)(F:I10→I10→Colour N ℂ)(d:FermionJet N V)
 (sk:∀i j,F j i= -F i j):bosonFirst e ε F d=bosonTransport e ε F d:=by
 unfold bosonFirst gaugeTangent
 simp only [mul_sub,Matrix.trace_sub,smul_sub,Finset.sum_sub_distrib]
 have H:(∑i:I10,∑j:I10,(sig10 i*sig10 j) • Matrix.trace (evenEmbed (F i j)*gaugeEvenVariation e ε (d j) i))=
   -bosonTransport e ε F d:=by
  unfold bosonTransport
  rw [Finset.sum_comm,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro i _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro j _
  rw [sk,evenEmbed_neg,neg_mul,Matrix.trace_neg,smul_neg,mul_comm (sig10 j)]
 change (1/2:ℂ) • bosonTransport e ε F d-(1/2:ℂ) • _=_
 rw [H];module

def bosonBoundaryJet(e:V)(ε:V32)(ψ:OddSpin N V)(F:I10→I10→Colour N ℂ)
 (T:Jet (Colour N ℂ))(d:FermionJet N V):Grass ℂ V:=
 ∑i:I10,∑j:I10,(sig10 i*sig10 j) •
  (Matrix.trace (evenEmbed (T i i j)*gaugeEvenVariation e ε ψ j)+
   Matrix.trace (evenEmbed (F i j)*gaugeEvenVariation e ε (d i) j))
theorem boson_boundary_split(e:V)(ε:V32)(ψ:OddSpin N V)(F:I10→I10→Colour N ℂ)
 (T:Jet (Colour N ℂ))(d:FermionJet N V):
 bosonTransport e ε F d=bosonBoundaryJet e ε ψ F T d-bulkPair e ε ψ T:=by
 rw [measured_bulk_trace]
 unfold bosonBoundaryJet bosonTransport
 simp only [smul_add,Finset.sum_add_distrib]
 abel

def fermionFirstCov(ψ χ:OddSpin N V)(d h:FermionJet N V):Grass ℂ V:=
 (1/2:ℂ) • ∑i:I10,(kineticPair (R:=ℂ) i χ (d i)+kineticPair (R:=ℂ) i ψ (h i))
def fermionBoundaryCov(ψ χ:OddSpin N V)(d h:FermionJet N V):Grass ℂ V:=
 ∑i:I10,(kineticPair (R:=ℂ) i (d i) χ+kineticPair (R:=ℂ) i ψ (h i))
lemma fermion_first_split(ψ χ:OddSpin N V)(d h:FermionJet N V):
 fermionFirstCov ψ χ d h=
 (∑i:I10,kineticPair (R:=ℂ) i ψ (h i))-(1/2:ℂ) • fermionBoundaryCov ψ χ d h:=by
 unfold fermionFirstCov fermionBoundaryCov
 simp only [Finset.sum_add_distrib]
 have H:(∑i:I10,kineticPair (R:=ℂ) i (d i) χ)= -(∑i:I10,kineticPair (R:=ℂ) i χ (d i)):=by
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro i _;exact kinetic_antisymmetric i χ (d i)
 rw [H];module
/-- For actual curvature and covariant derivative from the genuine
chart, the two bilinear first variations have exactly the boundary
jet sum. The relative normalized Lorentzian kinetic signs are
+1/4 boson and −1/2 gaugino. -/
theorem actual_bilinear_cancellation{R:Type*}[CommRing R](p:Chart R)(C:Bosons N R)(ev:R→+*ℂ)
 (e:V)(ε:V32)(ψ:OddSpin N V)(d:FermionJet N V):
 bosonFirst e ε (actualCurvature p C ev) d-
 fermionFirstCov ψ (oddCurvatureVariation e ε (actualCurvature p C ev)) d
   (fun i=>oddCurvatureVariation e ε (actualCurvJet p C ev i))=
 bosonBoundaryJet e ε ψ (actualCurvature p C ev) (actualCurvJet p C ev) d+
 (1/2:ℂ) • fermionBoundaryCov ψ (oddCurvatureVariation e ε (actualCurvature p C ev)) d
   (fun i=>oddCurvatureVariation e ε (actualCurvJet p C ev i)):=by
 rw [actual_boson_first _ _ _ _ (actualCurvature_skew p C ev),fermion_first_split,
     actual_Bianchi_bulk_pair p C ev e ε ψ]
 rw [boson_boundary_split e ε ψ _ (actualCurvJet p C ev) _]
 abel
#print axioms actual_boson_first
#print axioms boson_boundary_split
#print axioms actual_bilinear_cancellation
end AdS5CFT4.SUSY.MWAction
