import AdS5CFT4.SUSY.SchurAdS5Dirac
import AdS5CFT4.Protected.AdSRadialDimension
import AdS5CFT4.Protected.KKVectorRadial
/-! Selected four Schur families in the linearized AdS5×S5 KK spectrum,
Bonetti--Rastelli arXiv:1612.06514 §4.2, Table 1.
Reuse the independently verified scalar light mixing/radial equation
and actual Proca radial operator. The massive AdS5 spinor radial
equation is new in this lane. IIB fermionic mass/representation
assignments and the decomposition into N=2 multiplets are explicit
physical inputs, not reconstructed by matching the boundary spectrum. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurKK
open Real
open AdS5CFT4.Protected.KK
inductive Fam where | J | Gleft | Gright | T deriving DecidableEq
structure Quantum where
 Δ:ℝ
 j1:ℝ
 j2:ℝ
 R:ℝ
 r:ℝ
 F:ℝ
def charges(F:Fam)(n:ℕ):Quantum:=
 match F with
 | .J=>⟨n+2,0,0,(n+2:ℝ)/2,0,(n+2:ℝ)/2⟩
 | .Gleft=>⟨n+5/2,1/2,0,(n+2:ℝ)/2,-1/2,(n+1:ℝ)/2⟩
 | .Gright=>⟨n+5/2,0,1/2,(n+2:ℝ)/2,1/2,(n+1:ℝ)/2⟩
 | .T=>⟨n+3,1/2,1/2,(n+2:ℝ)/2,0,(n:ℝ)/2⟩
def schur(q:Quantum):Prop:=q.Δ-2*q.R-q.j1-q.j2=0 ∧ q.r+q.j1-q.j2=0
def h(q:Quantum):ℝ:=q.Δ-q.R
theorem physical_charges(F:Fam)(n:ℕ):schur (charges F n):=by
 cases F <;>constructor <;>simp [charges] <;>ring
theorem weights(n:ℕ):
 h (charges .J n)=(n+2:ℝ)/2 ∧
 h (charges .Gleft n)=(n+3:ℝ)/2 ∧
 h (charges .Gright n)=(n+3:ℝ)/2 ∧
 h (charges .T n)=(n+4:ℝ)/2:=by
 repeat' constructor <;>norm_num [h,charges] <;>ring
/-- n+2 is the scalar harmonic rank, not the color rank. The selected
light mass is n²−4, including the actual BF saturating n=0 case. -/
theorem scalar_family(n:ℕ)(d:ℝ)(D:2≤d):
 (∀z>0,radialBox (fun x:ℝ=>x^d) z=((n:ℝ)^2-4)*z^d) ↔ d=(charges .J n).Δ:=by
 have E:light (n+2:ℕ)=(n:ℝ)^2-4:=by unfold light;push_cast;ring
 rw [←E,standard_light_dimension (n+2) (by omega) d D]
 simp [charges]
theorem vector_family(n:ℕ)(d:ℝ)(D:2≤d):
 (∀z>0,RVector.actual_radial ((n:ℝ)*(n+2)) (RVector.mode d) z=0) ↔ d=(charges .T n).Δ:=by
 have E:(n:ℝ)*(n+2)=((n:ℝ)+1)^2-1:=by ring
 rw [E]
 have K:(1:ℝ)≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
 have W: (d-1)*(d-3)=((n:ℝ)+1)^2-1 ↔ d=(n:ℝ)+3:=by
   convert (RVector.vector_weights K D).1 using 1 <;>ring
 constructor
 · intro H;have Q:=H 1 one_pos
   rw [RVector.vector_read one_pos,one_rpow,one_mul,sub_eq_zero] at Q
   simpa [charges] using W.mp Q
 · intro H;have Q:=W.mpr (by simpa [charges] using H)
   intro z Z;rw [RVector.vector_read Z,Q,sub_self,mul_zero]
theorem fermion_families {m L:ℝ}(n:ℕ)(M:|m*L|=(n:ℝ)+1/2):
 standardDim m L=(charges .Gleft n).Δ ∧ standardDim m L=(charges .Gright n).Δ:=by
 rw [schur_tower_spinor n M];simp [charges]
/-- The h−j_F differences of each family are precisely 0,1,1,2,
independent of the physical internal S5 harmonic charge n. -/
theorem protected_short_family(n:ℕ):
 h (charges .J n)-(charges .J n).F=0 ∧
 h (charges .Gleft n)-(charges .Gleft n).F=1 ∧
 h (charges .Gright n)-(charges .Gright n).F=1 ∧
 h (charges .T n)-(charges .T n).F=2:=by
 repeat' constructor <;>norm_num [h,charges] <;>ring
#print axioms scalar_family
#print axioms vector_family
#print axioms fermion_families
#print axioms protected_short_family
end AdS5CFT4.SUSY.SchurKK
